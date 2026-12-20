"""Inspect the declaration graph exported by KernelReplay.lean --main-table.

The kernel graph records types, bodies and the constructors required for
inductives. The body graph follows only expressions of definitions, opaque
constants and theorems. All indices refer to the same table.
"""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
import gzip
import hashlib
import json


@dataclass(slots=True)
class Decl:
    kind: str
    module: str
    name: str
    kernel: tuple[int, ...]
    body: tuple[int, ...]


def links(text):
    return tuple(map(int, text.split(","))) if text else ()


def read_graph(path):
    rows = []
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf8") as data:
        header = next(data).rstrip("\n")
        if header != "id\tkind\tmodule\tname\tkernel\tbody":
            raise ValueError("incorrect header")
        for line in data:
            i, kind, module, name, kernel, body = line.rstrip("\n").split("\t")
            if int(i) != len(rows):
                raise ValueError(f"index out of sequence at {i}")
            rows.append(Decl(kind, module, name, links(kernel), links(body)))
    for row in rows:
        if not set(row.body).issubset(row.kernel):
            raise ValueError(f"unaccounted body edge for {row.name}")
        if any(not 0 <= i < len(rows) for i in row.kernel):
            raise ValueError(f"missing declaration under {row.name}")
    return rows


def parents(rows, root, column):
    p, q = {root: root}, deque([root])
    while q:
        i = q.popleft()
        for j in getattr(rows[i], column):
            if j not in p:
                p[j] = i
                q.append(j)
    return p


def path_to(rows, p, index):
    trail = [rows[index].name]
    while p[index] != index:
        index = p[index]
        trail.append(rows[index].name)
    return trail[::-1]


def classify(module):
    if module == "Second" or module.startswith("Second."):
        return "second"
    if module.split(".")[0] in {"Chen", "SpectralChen", "Conjectures",
                                "OnePlusTwoGRH", "BetaSharp", "AllEvenGRH", "CheckCounts"}:
        return "shared"
    return "library"


def checked_graph(file, root, targets):
    rows = read_graph(file)
    found = [i for i, d in enumerate(rows) if d.name == root and d.kind == "theorem"]
    if len(found) != 1:
        raise ValueError("theorem missing or ambiguous")
    k = parents(rows, found[0], "kernel")
    b = parents(rows, found[0], "body")
    if len(k) != len(rows):
        raise ValueError(f"table has {len(rows)-len(k)} declarations outside the root")
    axs = sorted(r.name for r in rows if r.kind == "axiom")
    if set(axs) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(f"unexpected axioms: {axs}")
    old = [i for i, d in enumerate(rows) if classify(d.module) == "shared"]
    issues = {d.name for d in rows if d.name in
              {"SignedReflection.quantitative_all", "SignedReflection.chen_grh",
               "SignedReflection.all_even_grh", "SignedReflection.count_positive",
               "SignedReflection.chen_statement", "SignedReflection.Reciprocal.Micro.reflected",
               "SignedReflection.Reciprocal.Micro.actual", "Second.Early.reflectedPrime_le_test105",
               "Second.Early.frame_F3_test105", "SpectralChen.Resolvent.prefixMask",
               "Second.Frames.ordered_diagonal_bound"}}
    if issues:
        raise ValueError(f"unexpected dependency: {issues}")
    paths = {}
    names = {rows[i].name: i for i in b}
    for name in targets:
        if name not in names:
            raise ValueError(f"no proof-body route to {name}")
        paths[name] = path_to(rows, b, names[name])
    summary = {
        "root": root,
        "kernel_declarations": len(rows),
        "kernel_theorems": sum(d.kind == "theorem" for d in rows),
        "body_reachable": len(b),
        "modules": len({d.module for d in rows}),
        "shared_declarations": len(old),
        "shared_modules": len({rows[i].module for i in old}),
        "axioms": axs,
    }
    print(json.dumps(summary, indent=2))
    return rows, k, b, paths, summary


def read_purposes(path):
    result = {}
    with path.open(encoding="utf-8-sig") as f:
        for line in f:
            cells = line.rstrip("\n").split("\t")
            if cells == ["module", "kernel", "body", "function_en", "function_zh"]:
                continue
            if len(cells) not in (3,5):
                raise ValueError(f"expected three or five fields in {path}")
            m, en, zh = cells[0], cells[-2], cells[-1]
            if m in result:
                raise ValueError(f"duplicate use record {m}")
            result[m] = (en, zh)
    return result


def export(rows, k, b, paths, summary, purposes, folder):
    folder.mkdir(exist_ok=True, parents=True)
    shared = [i for i, d in enumerate(rows) if classify(d.module) == "shared"]
    uses = read_purposes(purposes)
    missing = {rows[i].module for i in shared} - set(uses)
    if missing:
        raise ValueError("purposes missing for " + ", ".join(sorted(missing)))
    with (folder / "modules.tsv").open("w", encoding="utf8", newline="") as f:
        f.write("module\tkernel\tbody\tfunction_en\tfunction_zh\n")
        totals = Counter(rows[i].module for i in shared)
        bodies = Counter(rows[i].module for i in shared if i in b)
        for m, n in sorted(totals.items()):
            en, zh = uses[m]
            f.write(f"{m}\t{n}\t{bodies[m]}\t{en}\t{zh}\n")
    with (folder / "reuse.tsv").open("w", encoding="utf8", newline="") as f:
        f.write("id\tmodule\tkind\tname\tgraph\tcaller_id\n")
        for i in sorted(shared, key=lambda i: (rows[i].module, rows[i].name)):
            d = rows[i]
            role, parent = ("body", b[i]) if i in b else ("kernel", k[i])
            f.write(f"{i}\t{d.module}\t{d.kind}\t{d.name}\t{role}\t{parent}\n")
    with (folder / "entry-edges.tsv").open("w", encoding="utf8", newline="") as f:
        f.write("caller\tdependency\tedge\tcaller_id\tdependency_id\n")
        for i, d in enumerate(rows):
            if classify(d.module) != "second":
                continue
            for j in sorted(set(d.kernel)):
                if classify(rows[j].module) != "shared":
                    continue
                link = "body" if j in d.body else "kernel"
                f.write(f"{d.name}\t{rows[j].name}\t{link}\t{i}\t{j}\n")
    (folder / "main-summary.json").write_text(
        json.dumps({**summary, "paths": paths}, ensure_ascii=False, indent=2) + "\n", encoding="utf8")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("table", type=Path)
    p.add_argument("--root", default="Second.all_even_chen")
    p.add_argument("--out", type=Path)
    p.add_argument("--purposes", type=Path)
    p.add_argument("--paths", type=Path, help="declaration names to trace, one per line")
    args = p.parse_args()
    targets = args.paths.read_text(encoding="utf8").splitlines() if args.paths else []
    result = checked_graph(args.table, args.root, targets)
    if args.out:
        if not args.purposes:
            p.error("--out requires --purposes")
        export(*result, args.purposes, args.out)
        if args.table.suffix != ".gz":
            raw = args.table.read_bytes()
            gz = args.out / "main-root.tsv.gz"
            with gz.open("wb") as data, gzip.GzipFile(fileobj=data, mode="wb", filename="", mtime=0) as f:
                f.write(raw)
            if gzip.decompress(gz.read_bytes()) != raw:
                raise ValueError("compression check failed")
            print("Uncompressed table SHA-256", hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
