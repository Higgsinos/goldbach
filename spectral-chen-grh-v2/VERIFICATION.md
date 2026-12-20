# Reproducing the formal proof

The public statements are in [`Second.Statement`](Proof/Second/Statement.lean). Start with `Second.all_even_chen` for representations, or `Second.all_even_omega` for the two cardinalities. In each case the hypotheses quantify over zeros in the open critical strip of the Riemann zeta function and of the $L$-functions attached to primitive nonprincipal Dirichlet characters.

## 1. Inspect the statements

[`Second.all_even_positive`](Proof/Second/AllEvenGRH.lean) constructs the pair of critical-line hypotheses and supplies all range estimates. [`Second.combine_ranges`](Proof/Second/Combine.lean) uses $14,56,4600$ as its cuts in $\log N$. The smaller cuts and the comparison at $106$ are discharged in [`Second.ComposeEarly`](Proof/Second/ComposeEarly.lean) and [`Second.AllEvenGRH`](Proof/Second/AllEvenGRH.lean).

For example, the final statement in `Second.Statement` has the following conclusion. All variables are natural numbers.

```lean
(∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q) ∨
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ N = p+q*r
```

Both prime factors may be equal. The lower bound proved here is the positive integer count. The [two-layer identity](Proof/Second/Layers.lean) translates the factor list into Mathlib's $\Omega$ with multiplicity.

## 2. Pin the environment and check the sources

| Component | Release |
|---|---|
| Lean | [4.36.0](lean-toolchain), revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| Lake dependencies | [Locked manifest](lake-manifest.json) |
| Local build driver | [Python standard library](scripts/replay.py), Python 3.11 or later recommended |
| Analytic source attribution | [Credits](third-party/ATTRIBUTION.md) and [vendor hashes](third-party/sources.json) |

From the release directory, use a SHA-256 checker such as

```sh
sha256sum -c CHECKSUMS.sha256
sha256sum -c verification/sources.sha256
```

The first ledger covers every other file. The second isolates the proof and its verification inputs. Both check the bytes of the release. The repository attributes preserve line endings for the Lean sources. The compiler driver also checks each included upstream source against its digest before traversal.

## 3. Build and replay

With Lean and Lake on the path, use the pinned library cache.

```sh
lake exe cache get
lake env lean --version
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --cache .lake/audit --jobs 2 --kernel
```

Choose a previously unused directory in place of `.lake/audit` for a clean run. With an existing compiled Mathlib project, the corresponding last command is

```sh
python -B scripts/replay.py --lean /path/to/lean --mathlib /path/to/project --cache .lake/audit --jobs 2 --kernel
```

The supplied Mathlib build should match the locked revision. One worker is the default. The compiler starts a module only when its imported local modules have been checked. Direct local compilation uses `Proof/` as the source root, a separate object directory and the selected library search path. The cache key includes source and dependency signatures. Existing objects are accepted only after checking their stored digests. The driver verifies the sources, logs and object signatures again at the end of the build.

| Option | Work performed |
|---|---|
| `--plan` | Find the dependency order and test that all local source modules are included |
| No mode flag | Compile the selected modules or verify cached objects |
| `--scan` | Compile, export the main declaration table, inspect the roots, axioms and paths |
| `--kernel` | Perform the checks and replay the joint closure in an empty kernel environment |
| `--force` | Recompile the selected closure even if cache entries agree |

The last two verification modes use the default entry modules, without positional module names. A quick local check of an individual module can use, for example, `lake env python -B scripts/replay.py Second.Operators.TwoFactors`.

## 4. Read the verification record

The [release log](verification/replay.txt) records the full run, with local paths replaced by directory names. The [module index](verification/build-index.tsv) gives the producing batch, source line count and compiled digest of each module. The release build started with empty project object directories. The main scheduler compiled 891 modules and accepted 286 produced in parallel in the same build. The index records provenance for all 1,177. A serial replay from fresh sources can have different timings, batch names and object hashes.

The last line of a successful full run reports `Kernel replay from empty environment passed`. The release transcript records **8,407,709 ms** for this step. Its result covers the four main statements and seventeen companion checks. The [kernel driver](scripts/KernelReplay.lean) imports the elaborated constants for inspection, gathers their transitive dependencies and starts the logical replay in `mkEmptyEnvironment`. It accounts for mutual inductives, recursor rules and the quotient primitives. It checks each regenerated declaration for equality with the original. The checker rejects unsafe and partial declarations in the closure, missing constants, unapproved axioms and mismatched results.

| Selected roots | Declarations | Theorems | Modules of origin |
|---|---:|---:|---:|
| `Second.all_even_chen` alone | 153,339 | 119,406 | 3,547 |
| All 21 roots | 153,710 | 119,704 | 3,573 |

The origin counts include Lean and Mathlib. In both cases the only axioms are `Classical.choice`, `Quot.sound` and `propext`. The two analytic hypotheses are parameters of the theorems. The small binary certificate and the interval checks are proved by reduction and mathematical lemmas within this closure.

## 5. Follow the single-root graph

The separately exported [main table](verification/main-root.tsv.gz) has six tab-separated columns. The id is a zero-based row number. The next three columns give the declaration kind, module and name. The last two list dependencies as comma-separated ids.

- `kernel` records the constants needed for kernel replay, including types and recursor data.
- `body` follows occurrences in theorem proofs and definition bodies. A traversal using these edges alone reaches 152,455 declarations from the representation theorem. The [86 named paths](verification/main-summary.json) were checked in this relation.

The table can be inspected without compiling Lean.

```sh
python -B scripts/check_table.py verification/main-root.tsv.gz
```

For an independent reproduction of the named paths and the use tables, run the following from this directory after step 3. The same commands also work with `verification/main-root.tsv.gz` as the input table. A Python interpreter can be used for the first command on systems with different shell quoting conventions.

```sh
python -c "import json,pathlib; p=pathlib.Path; s=json.loads(p('verification/main-summary.json').read_text(encoding='utf8')); p('.lake/audit/targets.txt').write_text('\n'.join(s['paths'])+'\n',encoding='utf8')"
python -B scripts/check_table.py .lake/audit/main-root.tsv --paths .lake/audit/targets.txt --purposes verification/modules.tsv --out .lake/audit/report
```

The [formula index](verification/equations.md) gives the page in each paper, source locations and declaration ids. [`modules.tsv`](verification/modules.tsv) describes the role of each shared origin module in English and Chinese. [`reuse.tsv`](verification/reuse.tsv) enumerates the 7,924 shared declarations in the main closure, 7,915 of which are reachable on body paths. [`entry-edges.tsv`](verification/entry-edges.tsv) records all direct references from `Second` into that library. Library names identify the origin of a declaration. The two relations give its precise logical use.

The [mathematical guide](PROOF_MAP.md) and its chapters on [tensor evolution](verification/flow.md), [reflection](verification/frames.md), [lower cells](verification/early.md) and [modulus limits](verification/level.md) explain the inequalities. The independent checks of the realisations, moduli and sign comparisons have their own [entry module](Proof/Second/Checks.lean). This separation allows a reviewer to trace the main representation theorem without those extra roots.
