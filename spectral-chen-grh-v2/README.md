# Resolvents and character spectra for Chen representations of every even integer under GRH

**Zhe Wei** · [中文说明](README.zh-CN.md) · [Concise paper](paper/concise.pdf) · [Full paper](paper/characters.pdf) · [中文简本](paper/concise-zh.pdf) · [中文详本](paper/characters-zh.pdf)

**Theorem.** Assume RH for the Riemann zeta function and GRH for every primitive nonprincipal Dirichlet character. For **every even integer $N\ge4$**, there are primes giving at least one of the representations

$$
N=p+q \qquad\text{or}\qquad N=p+qr .
$$

The factors $q,r$ may coincide. With $\Omega$ counting prime factors with multiplicity and $R_j(N)$ counting primes $p<N$ such that $N-p\ge2$ and $\Omega(N-p)=j$, the result is $R_1(N)+R_2(N)\ge1$.

[**Lean statements**](Proof/Second/Statement.lean) · [Proof by ranges](Proof/Second/AllEvenGRH.lean) · [Formula index](verification/equations.md) · [Proof map](PROOF_MAP.md) · [Verification](VERIFICATION.md) · [Replay log](verification/replay.txt)

## Abstract

At a fixed $N$, the prime factors of $m=N-p$ define a real vector on pairs. A relative resolvent trace converts its squared norm into a signed response. Two types of legal products retain positive response and require no three-factor correction. This is where the second layer enlarges the range of the operator comparison.

On the prime sample a tensor Fourier expansion and a contraction of the coefficients control the mean response. For the reflected equation $p+qrs=N$, a Gram matrix measures correlations on the full unit group of the **actual modulus**. The inducing **primitive conductor** enters the analytic bound on the long prime sums. Mellin transforms, estimates on the critical line and directed integer bounds give a strict inequality at the same $N$. A binary translation certificate covers the lower endpoint, and a uniform estimate handles the whole final half-line.

## What is checked

| Check | Result |
|---|---|
| Project sources | 1,177 Lean modules, 233,508 lines |
| Single root [`Second.all_even_chen`](Proof/Second/Statement.lean) | 153,339 kernel declarations, 119,406 theorems |
| Proof and definition bodies | 152,455 declarations reached, [86 selected paths](verification/main-summary.json) |
| Full replay | **Passed** from an empty Lean kernel environment, 153,710 declarations across 21 verification entries |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |

RH and GRH occur as quantified hypotheses in both public theorem statements. All finite calculations used in the proof are included. The [page references for the four manuscripts](verification/equations.md) connect the printed numbers to source lines and distinguish main proof dependencies from separate checks.

## Where a spectral estimate changes the sign

Put $L=\log N$. The following comparisons keep the interval, normalisation and the remaining bounds fixed. The numbers are margins in two **sufficient inequalities**.

| Interval of $L$ | Estimate used | With the indicated weakening |
|---|---:|---:|
| $[14.0625,14.125)$ | $+0.002404998$ | $\le-0.0048531013$ after taking absolute values of the blocks before the signed sum modulo $105$ |
| $[122.25,122.5)$ | $>0.000418$ | $<-0.000200$ with unit attenuation on the last part of the tensor evolution |

The [modulo 105 calculation](Proof/Second/Early/LowAblation.lean) identifies its actual integer row. The [tensor comparison](Proof/Second/Sensitivity.lean) retains the same reflected term. Each measures the effect of one estimate within the displayed proof.

## How the ranges meet

| Range | Method | Details |
|---|---|---|
| $4\le N,\ L<14$ | Binary prime translations through $1\,210\,000$ | [First-prime certificate](Proof/Chen/Finite/BinaryQuant.lean) |
| $14\le L<56$ | Three overlapping families of cells, including signed finite Fourier sums and paired character estimates | [Lower range](verification/early.md) |
| $56\le L<4600$ | Finite tensor evolution, reflected Gram matrices and verified interval comparisons | [Ordinary estimates](verification/flow.md) · [Reflection](verification/frames.md) |
| $4600\le L$ | Uniform tensor bound, three harmonic modes and two long-window estimates | [Half-line](Proof/Second/Flow/InfiniteAssembly.lean) |

The [modulus audit](verification/level.md) follows both the original and the reflected progressions. The proof uses no distribution theorem above level $1/2$.

## Reproduce the proof

Use Lean 4.36.0, the pinned Mathlib checkout and Python 3.11 or later. Run from this directory.

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel --jobs 2
```

The default one-worker setting is also supported. [Verification instructions](VERIFICATION.md) cover clean builds, an existing Mathlib installation, inspection of the dependency table, and the distinction between a scan and a replay.

## Files

- [`paper/`](paper/) contains the four manuscripts in PDF and TeX. The [source guide](paper/README.md) lists the entry points.
- [`Proof/Second/`](Proof/Second/) contains the operator construction, the spectral estimates and the final assembly. The remaining trees in [`Proof/`](Proof/) supply the analytic library, counting identities, finite arithmetic and the small binary certificate.
- [`scripts/`](scripts/) contains the dependency-ordered compiler driver, graph checker and Lean replay program. [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json) pin the environment.
- [`verification/`](verification/) holds the proof tables, mathematical cross-references, source hashes and replay record. [`PROOF_MAP.md`](PROOF_MAP.md) is the guide from the count to the operators.
- [`RESEARCH.md`](RESEARCH.md) describes the changes in the mathematical argument and the role of spectral information at each stage.
- [`third-party/`](third-party/ATTRIBUTION.md) identifies the nine included upstream modules and their original authors. [`CHECKSUMS.sha256`](CHECKSUMS.sha256) covers every other release file.

[Citation](CITATION.cff) · [Apache 2.0](LICENSE) · [Notices](NOTICE)
