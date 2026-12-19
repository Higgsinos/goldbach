# Paper and formal proof · 论文与形式化证明

[English paper](paper/characters.pdf) · [中文论文](paper/characters-zh.pdf) · [Theorem](Proof/AllEvenGRH.lean) · [Verification](#verification)

## Reading the implication

Start with `SignedReflection.chen_statement`. Its arguments `hz` and `hL` concern zeros of the Riemann zeta function and primitive nonprincipal Dirichlet $L$-functions. The remaining arguments specify the integer, its lower bound and its parity. [`CriticalStrip`](Proof/Chen/GRH/CriticalStrip.lean) packages the two hypotheses. [`RightHalf`](Proof/Chen/GRH/RightHalf.lean) handles induction of characters, the omitted Euler factors and the boundary of the strip.

The main count [`quantitative_all`](Proof/AllEvenGRH.lean) uses the [set of first primes](Proof/Chen/Count/Quantitative.lean). It branches at $L=\log N=21$ and $42.28$. As a separate check, [`by_intervals`](Proof/CheckCounts.lean) supplies [all eight interval proofs](Proof/Chen/Count/IntervalAssembly.lean) one at a time. Both paths include the same finite certificate and infinite range.

从 `chen_statement` 逆读时，先看两个零点条件，再看 `quantitative_all` 的计数集合。每个首素数只计一次。`by_intervals` 逐一传入八段已经证明的估计，便于核对交界处的严格与非严格不等号。两种接合都覆盖有限起点和无穷尾段。

## The spectral argument · 谱估计

The section numbers agree in both editions. A reference such as `T8_T9` denotes the name within its Lean namespace.

| Paper | Lean source and mathematical role |
| --- | --- |
| §1 (P1) | [`comparison`](Proof/SpectralChen/Count/GlobalRows.lean) in the namespace `SpectralChen.Intervals.Rows` compares the weight on legal partners with the whole row minus the marked and three-factor charges. [`GlobalTriples`](Proof/SpectralChen/Count/GlobalTriples.lean) orders the distinct prime factors. |
| §2 | [`GRH.quadratic` and `GRH.quadratic_star`](Proof/Chen/GRH/TrueWindow.lean) give the primitive quadratic transform and account for removed prime powers. [`GRH.joint_hits`](Proof/Chen/GRH/TrueProgression.lean) applies the estimate at the joint modulus. [`TrueMicro`](Proof/Chen/GRH/TrueMicro.lean) treats the lower range. |
| §3 (T1) | The [ordered sample](Proof/SpectralChen/Reflection/) sums over $q,r,s$. Lean evaluates the residue test at $qrs$. The paper writes the test on the reflected integer $N-qrs$. The condition $d\mid N-qrs$ is the same congruence. |
| §3, unit classes | [`raw_pairs`](Proof/SpectralChen/Characters/GlobalCharacterMoment.lean) evaluates the character Gram matrix. [`residue_parseval` and `nonprincipal_parseval`](Proof/SpectralChen/Characters/GlobalCharacterPlancherel.lean) identify the full and projected energies. Nonunits contribute zero. |
| §3, matrix coefficient | [`Rectangle.centered_bound`](Proof/SpectralChen/Characters/GlobalCharacterMellin.lean) acts on the nonprincipal part. The short coefficients stay at modulus $d$. [`twist_changeLevel`](Proof/SpectralChen/Characters/GlobalCharacterRectangle.lean) changes the level of the long window to its [primitive conductor](Proof/SpectralChen/Characters/GlobalCharacterConductor.lean). |
| §3 (T9), (T8) | [`collision_bound`](Proof/SpectralChen/Characters/GlobalCharacterSpacing.lean) bounds the surviving pairs. [`integrated`](Proof/SpectralChen/Reflection/GlobalOrderedIntegrated.lean) applies Mellin inversion. [`Moment.T8`](Proof/SpectralChen/Reflection/GlobalOrderedMoment.lean) and [`Cell.T8_T9`](Proof/SpectralChen/Reflection/GlobalOrderedBound.lean) give the arithmetic discrepancy bound. |
| §4 (T5) | The [Poisson identity](Proof/SpectralChen/Reflection/GlobalOrderedPoisson.lean), [zeros](Proof/SpectralChen/Reflection/GlobalOrderedZeros.lean), [higher powers](Proof/SpectralChen/Reflection/GlobalOrderedPowers.lean) and [prime window](Proof/SpectralChen/Reflection/GlobalOrderedPrime.lean) yield estimates on the critical line. The [pinned analytic inputs](third-party/ATTRIBUTION.md) include the explicit formula and zero counts. |
| §5 | [Reciprocal sums and products](Proof/Chen/Estimates/Common/) control the masses of logarithmic intervals. The [grid lower bound](Proof/SpectralChen/Reflection/GlobalOrderedGridClock.lean) begins at $9.875$. |
| §6 | [`recurrence`](Proof/SpectralChen/Samples/GlobalSignedStep.lean) preserves both error signs. [Binning](Proof/SpectralChen/Transfer/GlobalResolventBins.lean), [transport](Proof/SpectralChen/Transfer/GlobalResolventTransport.lean) and [`Guarded.paid`](Proof/SpectralChen/Transfer/GlobalResolventGuarded.lean) reduce the comparison to finite arrays. [Decoding](Proof/SpectralChen/Clocks/GlobalLaneView.lean) restores real inequalities. |
| §§7–8 | The table below locates the eight proofs. Their inputs are [early](Proof/Chen/Estimates/Early/), [middle](Proof/Chen/Estimates/Middle/) and [upper](Proof/Chen/Estimates/Upper/) arithmetic estimates. |
| §9 | [Prime spectrum](Proof/Chen/Tail/HalfPrimeSpectrum.lean) and [reflected spectrum](Proof/Chen/Tail/HalfReflectedSpectrum.lean) feed [`HalfLine.retained` and `HalfLine.quantitative`](Proof/Chen/Tail/HalfLine.lean). |
| §10 | A comparison in the paper holds the long window and normalization fixed. It explains why retaining unit-class orthogonality matters. The numerical proof uses the uniform bound `Rectangle.actual_bound` and does not spend the additional saving from the principal frequency. |
| §11 | [Finite bits](Proof/Chen/Finite/BinaryBits.lean), [soundness](Proof/Chen/Finite/BitSound.lean), [primality](Proof/Chen/Finite/BitPrime.lean) and [cardinality](Proof/Chen/Finite/BinaryQuant.lean) prove the small range. [`counts_exact`](Proof/Chen/Count/OmegaCount.lean) adds prime squares. |

In the character modules the integer parameter of `residueSignal` is called `f`. At the application in `Rectangle.centered_bound` this parameter is the full modulus `n`, denoted $d$ in the paper. The primitive conductors are divisors of that integer.

论文中 $d$ 为原模数，$f$ 为本原导子。Lean 的通用引理用形参 `f` 表示变换的模数，在 `Rectangle.centered_bound` 中代入的是原模数 `n`。短窗非单位点须保留零值。第 10 节在同一组参数下比较两种估计，正文的定量证明采用 `actual_bound`，主特征能量的额外扣除不计入数字余量。

## Coverage · 全域接合

For $L<14$, [`finite_count`](Proof/Chen/Finite/BinaryQuant.lean) uses $e^{14}<1\,210\,000$. For $L\ge4600$, [`HalfLine.quantitative`](Proof/Chen/Tail/HalfLine.lean) proves the stronger bound with denominator $20L^2$. Between them, the interfaces use left-closed, right-open intervals. Some individual cells extend past the interface endpoint.

| Range | $L$ | Cells | Lean |
| --- | --- | ---: | --- |
| S02 | $[14,21)$ | 112 | [`s02`](Proof/Chen/Intervals/S02/S02.lean) |
| S03 | $[21,42.28)$ | 195 | [`s03`](Proof/Chen/Intervals/S03/S03.lean) |
| S04 | $[42.28,50)$ | 66 | [`s04`](Proof/Chen/Intervals/S45/S45.lean) |
| S05 | $[50,56)$ | 80 | [`s05`](Proof/Chen/Intervals/S45/S45.lean) |
| S06 | $[56,62)$ | 96 | [`s06`](Proof/Chen/Intervals/S678/S678.lean) |
| S07 | $[62,67)$ | 80 | [`s07`](Proof/Chen/Intervals/S678/S678.lean) |
| S08 | $[67,106)$ | 156 | [`s08`](Proof/Chen/Intervals/S678/S678.lean) |
| S09 | $[106,4600)$ | 724 | [`s09`](Proof/Chen/Intervals/S09/S09.lean) |

The 1,509 cells cover intervals of $L$. The lower 201 cells use the residue test modulo 105. At $L=29.125$ the last 106 cells of S03 begin using the long-window bound. On the half-line, the retained weight is at least $0.009208\,NV_N(z)/6$. The cap $L/4$ per first prime and the product bound give

$$
\frac{L^2R_*(N)}{N}\ \ge\ \frac{2}{3}\,0.009208\,\frac{0.738}{0.089}>\frac{1}{20}.
$$

表中的 1,509 个单元覆盖连续的对数区间。前 201 个单元应用模 105 的剩余类检验。S03 的后 106 个单元从 $L=29.125$ 起采用长窗界。小端的位向量证书覆盖至 1,210,000，无穷尾段在 $L=4600$ 处接入。

## Verification

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) fix the Lean and dependency versions. Use a fresh checkout and a new cache for an independent run. The Python driver uses only the standard library.

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel --cache .lake/replay
```

The default plan has 512 local Lean modules, including the nine [pinned analytic modules](third-party/sources.json), and 133 direct external imports. The driver builds one module at a time with two Lean threads. It checks the source and imported artifacts before reusing a cached module. Resume an interrupted build with the same command. Use a different path after `--cache` for a separate run. The release excludes compiled objects.

For a focused check of the character calculation or a dependency audit, run one of

```sh
lake env python -B scripts/replay.py SpectralChen.Characters.GlobalCharacterMellin
lake env python -B scripts/replay.py --scan
```

The first checks just the selected module and its imports. The second builds the full graph and checks the proof dependencies, stopping before empty-environment replay. With a matching, prebuilt Mathlib checkout, the following form works offline. Supply the executable and the path containing the built Mathlib and its packages.

```sh
python -B scripts/replay.py --lean /path/to/lean --mathlib /path/to/mathlib4 --kernel
```

[`KernelReplay.lean`](scripts/KernelReplay.lean) reads declaration data with environment extensions disabled. It checks the defining module and theorem status of each of these roots, all in `SignedReflection`.

| Source | Theorems |
| --- | --- |
| [AllEvenGRH](Proof/AllEvenGRH.lean) | `quantitative_all`, `chen_grh`, `count_positive`, `all_even_grh`, `chen_statement` |
| [CheckCounts](Proof/CheckCounts.lean) | `by_intervals`, `omega_positive_iff`, `chen_omega`, `if_no_binary` |

The audit rejects unsafe and partial declarations and allows only `propext`, `Classical.choice` and `Quot.sound` as axioms in the transitive closure. A second traversal from `quantitative_all` alone checks that both Parseval identities, the centered reflection bound, `T8_T9`, the finite count and the half-line count occur in its proof. The kernel reconstructs the union starting from an empty environment and compares every resulting declaration with its input.

核验时，`--plan` 只检查源码来源与导入图，`--scan` 还会编译并追踪定理的传递依赖，`--kernel` 进一步从空环境重放。九个入口的公理白名单只有 `propext`、`Classical.choice` 和 `Quot.sound`。GRH 是定理的显式前提。程序另从 `quantitative_all` 单独追踪，核对两条帕塞瓦尔恒等式、中心化反射界、`T8_T9`、有限段与无穷段都进入该定理的证明。

The `Proof terms` lines trace four paths in the reflection estimate. Each arrow is checked in the value of the preceding theorem. The longest path runs from `Cell.T8_T9` through the centered matrix coefficient to `raw_pairs`. The other paths check the conductor change, the collision bound and the integral estimate `Moment.T8`.

输出中的 `Proof terms` 逐箭头检查前一个定理的证明项是否直接调用后一个定理。四条路径分别追踪单位类正交、长窗降导子、同类点对上界与梅林积分。

### Dependency counts · 依赖计数

With Lean 4.36.0 and the pinned dependencies, the two traversals give the following counts. They include the standard library and Mathlib. Each row counts a declaration at most once.

| Roots | Declarations | Theorems | Defining modules |
| --- | ---: | ---: | ---: |
| All nine entry points | 94,218 | 73,932 | 3,017 |
| `quantitative_all` alone | 94,183 | 73,904 | 3,015 |

上表统计参与证明的声明及其所属模块，包含 Lean 标准库和 Mathlib。第二行是第一行的子集。两次遍历得到相同的三个基础公理。运行 `--kernel` 时，程序将第一行的声明在空环境中逐一重建并核对。

## Integrity · 文件校验

The [release checksums](CHECKSUMS.sha256) cover all distributed files except the checksum list itself. From the repository root, run `sha256sum -c CHECKSUMS.sha256` on systems with GNU coreutils.

在 Windows 上，可在解压后的仓库根目录用 PowerShell 核对同一份清单。

```powershell
$ErrorActionPreference = 'Stop'
Get-Content -LiteralPath CHECKSUMS.sha256 | ForEach-Object {
    $expected, $name = $_ -split '  ', 2
    $actual = (Get-FileHash -LiteralPath $name -Algorithm SHA256).Hash
    if ($actual -ne $expected) { throw "Digest mismatch for $name" }
}
Write-Output 'All SHA-256 checks passed.'
```
