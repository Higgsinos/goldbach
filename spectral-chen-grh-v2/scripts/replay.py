"""Compile the Lean sources for the two-layer Chen theorem, in dependency order.

With Lean 4.36.0 and the pinned Mathlib cache installed:
  lake env python -B scripts/replay.py --kernel
  lake env python -B scripts/replay.py --plan
  lake env python -B scripts/replay.py SpectralChen.Characters.GlobalCharacterMellin

An existing Mathlib build can also be selected with --mathlib DIR.
Use a new cache directory for an independent build.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import time
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
PROOF = PROJECT / "Proof"
VENDOR = PROJECT / "third-party" / "sources.json"
ENTRIES = ["Second.Statement", "Second.Checks"]


def options():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("roots", nargs="*", help="Lean module names or files, default Second.Statement and Second.Checks")
    p.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    p.add_argument("--mathlib", type=Path, help="Lake project, built mathlib4 checkout, or lib/lean directory")
    p.add_argument("--cache", type=Path, default=PROJECT / ".lake" / "replay")
    p.add_argument("--jobs", type=int, choices=[1, 2], default=1, help="concurrent Lean processes")
    p.add_argument("--force", action="store_true", help="rebuild the selected closure")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="print the dependency order without building")
    mode.add_argument("--kernel", action="store_true", help="replay the public and diagnostic roots in an empty environment")
    mode.add_argument("--scan", action="store_true", help="audit the public and diagnostic roots without kernel replay")
    args = p.parse_args()
    if args.roots and (args.kernel or args.scan):
        p.error("--kernel and --scan apply to the full project, omit positional arguments")
    return args


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(value):
    return sha(json.dumps(value, sort_keys=True).encode())


def artifacts(obj):
    """Check the actual bytes on cache hits, including Lean module facets."""
    paths = [obj, obj.with_suffix(".ir"), Path(str(obj) + ".private"), Path(str(obj) + ".server")]
    return {p.name: sha(p.read_bytes()) for p in paths if p.is_file()}


def libraries(mathlib):
    # Never inherit a project build or temporary .oleans from LEAN_PATH.
    lib = Path(".lake/build/lib/lean")
    if mathlib:
        base = mathlib.resolve()
        candidates = [base, base / lib, base / ".lake/packages/mathlib" / lib]
    else:
        candidates = [Path(x).resolve() for x in os.getenv("LEAN_PATH", "").split(os.pathsep) if x]
        candidates.append(PROJECT / ".lake/packages/mathlib" / lib)
    for path in candidates:
        if not (path / "Mathlib.olean").is_file():
            continue
        result = [path]
        if path.parts[-4:] == lib.parts:
            package = path.parents[3]
            packages = package.parent if package.parent.name == "packages" else package / ".lake/packages"
            if packages.is_dir():
                result += [d / lib for d in sorted(packages.iterdir()) if (d / lib).is_dir()]
        return list(dict.fromkeys(result))
    if mathlib:
        raise ValueError(f"no Mathlib.olean under {mathlib}")
    return []  # Std-only roots can be checked without Mathlib.


def main(args):
    lean = shutil.which(args.lean)
    if not lean:
        raise ValueError("lean not found, use --lean PATH or lake env")
    lean = os.path.abspath(lean)
    env = dict(os.environ, LEAN_PATH="", LEAN_SRC_PATH="")

    def query(*flags):
        run = subprocess.run([lean, *flags], cwd=PROJECT, env=env, capture_output=True, encoding="utf8")
        if run.returncode:
            raise ValueError(f"lean {flags} failed\n{run.stdout}{run.stderr}")
        return run.stdout.strip()

    version = query("--version")
    if not re.search(r"version 4\.36\.0,", version):
        raise ValueError(f"expected Lean 4.36.0, got {version}")
    std = Path(query("--print-libdir")).resolve()
    libs = libraries(args.mathlib)
    cache = args.cache.resolve()
    pins = json.loads(VENDOR.read_text("utf8"))["files"]
    for file, expected in pins.items():
        if sha((PROJECT / file).read_bytes()) != expected:
            raise ValueError(f"upstream digest mismatch: {file}")
    if cache.is_relative_to(PROOF):
        raise ValueError("choose a cache outside Proof/")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [cache, *libs]))
    search = [PROOF, *libs, std, std.parents[1] / "src/lean"]
    env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, search))
    print(version, "\nMathlib:", libs[0] if libs else "not found (use --mathlib for Mathlib roots)", flush=True)

    def module(path):
        for root in sorted(search, key=lambda x: len(x.parts), reverse=True):
            if path.is_relative_to(root):
                return ".".join(path.relative_to(root).with_suffix("").parts)
        raise ValueError(f"outside source roots: {path}")

    def target(name):
        for base in (Path.cwd(), PROOF):
            if (base / name).is_file():
                return module((base / name).resolve())
        return name.removesuffix(".lean").replace("\\", ".").replace("/", ".")

    targets = list(dict.fromkeys(map(target, args.roots or ENTRIES)))
    plan, active, external = {}, [], {}

    def visit(name):
        if name in plan or name in external:
            return
        if name in active:
            raise ValueError("import cycle: " + " -> ".join(active + [name]))
        if not all(part.isidentifier() for part in name.split(".")):
            raise ValueError(f"invalid module name: {name}")
        rel = Path(*name.split(".")).with_suffix(".lean")
        source = PROOF / rel
        if not source.is_file():
            for lib in [std, *libs]:
                obj = lib / rel.with_suffix(".olean")
                if obj.is_file() and name not in targets:
                    external[name] = digest(artifacts(obj))
                    return
            raise ValueError("missing module " + " -> ".join(active + [name]))
        data = source.read_bytes()
        active.append(name)
        scanned = len(plan) + len(active)
        if scanned == 1 or scanned % 50 == 0:
            print(f"Reading imports [{scanned}] {name}", flush=True)
        lines = query("--src-deps", str(source)).splitlines()
        deps = list(dict.fromkeys(module((PROJECT / s).resolve()) for s in lines if s))
        for dep in deps:
            visit(dep)
        active.pop()
        plan[name] = PROOF, rel, sha(data), deps

    for name in targets:
        visit(name)
    if not args.roots:
        missing = {module(p) for p in PROOF.rglob("*.lean")} - plan.keys()
        if missing:
            raise ValueError(f"unreachable local modules: {sorted(missing)}")
    if args.plan:
        for name in plan:
            print(name)
        print(len(plan), "local modules,", len(external), "direct external imports")
        return

    print(f"Checking {len(plan)} modules in {cache}", flush=True)
    base = [version, sha((PROJECT / "lake-manifest.json").read_bytes()), sha(Path(__file__).read_bytes())]
    signatures = external.copy()
    count = 0
    index = {name: i for i, name in enumerate(plan, 1)}
    started = time.monotonic()

    def is_long_price(name):
        return name.startswith("Second.Frames.MiddleExactBundle")

    # Import chains for head prices, the middle blocks and the high clocks
    # are independent.  Start their upstream lemmas early and pair the
    # longest reduction jobs with other work rather than with each other.
    critical = {}
    for name in reversed(plan):
        size = (plan[name][0] / plan[name][1]).stat().st_size
        cost = 1 + min(6, size // 100000)
        if is_long_price(name):
            cost += 45
        critical[name] = critical.get(name, 0) + cost
        for dep in plan[name][3]:
            if dep in plan:
                critical[dep] = max(critical.get(dep, 0), critical[name])

    def run_module(name):
        root, rel, src, deps = plan[name]
        i = index[name]
        obj = cache / rel.with_suffix(".olean")
        record = obj.with_suffix(".json")
        log = obj.with_suffix(".log")
        flags = ["--tstack=131072", "-j1" if name.startswith("Second.") else "-j2"]
        if not name.startswith("Second.") and (root / rel).relative_to(PROJECT).as_posix() not in pins:
            flags.append("-DautoImplicit=false")
        if name.startswith("Chen.") or name in ENTRIES:
            flags.append("-DrelaxedAutoImplicit=false")
        key = digest([base, name, src, flags, [(d, signatures[d]) for d in deps]])
        old = {}
        if not args.force and record.is_file() and obj.is_file() and log.is_file():
            try:
                old = json.loads(record.read_text("utf8"))
            except ValueError:
                pass
            if not isinstance(old, dict):
                old = {}
        state = {"key": key}
        if old and old.get("key") == key:
            state.update(objects=artifacts(obj), log=sha(log.read_bytes()))
        built = "objects" not in state or old != state
        if built:
            stamp = time.monotonic()
            print(f"[{i}/{len(plan)}] {name}", flush=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            record.unlink(missing_ok=True)
            cmd = [lean, *flags, f"--root={root}", "-o", str(obj), str(root / rel)]
            with log.open("wb") as out:
                rc = subprocess.run(cmd, cwd=PROJECT, env=env, stdout=out, stderr=subprocess.STDOUT).returncode
            output = log.read_bytes()
            if rc or not obj.is_file() or b"declaration uses 'sorry'" in output:
                sys.stderr.write(output.decode("utf8", "replace")[-5000:])
                raise ValueError(f"failed {name}, see {log}")
            if src != sha((root / rel).read_bytes()):
                raise ValueError(f"source changed while compiling {name}")
            state.update(objects=artifacts(obj), log=sha(output))
            record.write_text(json.dumps(state), encoding="utf8")
            elapsed = time.monotonic() - stamp
            if elapsed > 45:
                print(f"Finished {name} in {elapsed:.1f} s", flush=True)

        if name in targets:
            print(f"{name}: {log}", flush=True)
            print(log.read_text("utf8", errors="replace"), end="")
        return digest([key, state["objects"]]), int(built)

    # Only schedule a dependent after all its verified objects and hashes
    # have been recorded. Recheck the source tree before importing the roots.
    graph = TopologicalSorter({
        name: [d for d in item[3] if d in plan] for name, item in plan.items()
    })
    graph.prepare()
    queue, running = [], {}
    completed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            queue.extend(graph.get_ready())
            queue.sort(key=lambda n: (-critical[n], index[n]))
            while queue and len(running) < args.jobs:
                busy = any(is_long_price(n) for n in running.values())
                j = next((j for j, n in enumerate(queue)
                          if not busy or not is_long_price(n)), None)
                if j is None:
                    break
                name = queue.pop(j)
                running[pool.submit(run_module, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                name = running.pop(task)
                signatures[name], built = task.result()
                count += built
                completed += 1
                graph.done(name)
                if completed % 10 == 0 or completed == len(plan):
                    print(f"Verified {completed}/{len(plan)} in {time.monotonic()-started:.1f} s", flush=True)
    for name, (root, rel, src, _) in plan.items():
        if sha((root / rel).read_bytes()) != src:
            raise ValueError(f"source changed during build: {name}")
        obj = cache / rel.with_suffix(".olean")
        state = json.loads(obj.with_suffix(".json").read_text("utf8"))
        if sha(obj.with_suffix(".log").read_bytes()) != state["log"]:
            raise ValueError(f"log changed during build: {name}")
        if signatures[name] != digest([state["key"], artifacts(obj)]):
            raise ValueError(f"object changed during build: {name}")
    print(f"Checked {len(plan)} local modules, built {count}, reused {len(plan)-count}")
    print(f"Elapsed build time {time.monotonic()-started:.1f} s", flush=True)


    if args.kernel or args.scan:
        cmd = [lean, "--tstack=131072", "-j2", "--run", str(HERE / "KernelReplay.lean"),
               str(cache)]
        for check in (cmd + ["--main-table"], [sys.executable, "-B", str(HERE / "check_table.py"),
                                               str(cache / "main-root.tsv")]):
            sys.stdout.flush()
            rc = subprocess.run(check, cwd=PROJECT, env=env).returncode
            if rc:
                raise ValueError(f"single-root audit failed, exit code {rc}")
        if args.scan:
            cmd += ["--scan"]
        sys.stdout.flush()
        rc = subprocess.run(cmd, cwd=PROJECT, env=env).returncode
        if rc:
            raise ValueError(f"kernel check failed, exit code {rc}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    sys.stderr.reconfigure(encoding="utf8")
    try:
        main(options())
    except (OSError, ValueError) as error:
        sys.exit(f"replay: {error}")
