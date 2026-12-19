# Character spectra and Chen representations of every even integer under GRH

**Zhe Wei** · [中文说明](README.zh-CN.md) · [Paper](paper/characters.pdf) · [中文论文](paper/characters-zh.pdf) · [Lean theorem](Proof/AllEvenGRH.lean) · [Proof map](PROOF_MAP.md)

## Abstract

Assume the generalized Riemann hypothesis for Dirichlet $L$-functions. For every even integer $N\ge 4$, more than $N/(1000\log^2 N)$ primes $p$ have a partner $N-p$ which is prime or a product of two distinct primes. For $\log N\ge 4600$ the denominator improves to $20\log^2 N$. In particular, every such $N$ admits a Chen representation.

The key spectral estimate treats the reflection $p=N-qrs$ at fixed $N$. On the critical Mellin line the two long prime sums give the square of a character multiplier. The short prime sum is projected off the constants **at the original modulus**. Its energy counts pairs in the same unit class. The two long sums can then be estimated at their primitive conductors using the zero spectrum. A signed comparison on divisibility conditions transfers these bounds to Chen's weighted count.

## The count and the hypothesis

Put $L=\log N$. Let $R_j(N)$ count first primes $p<N$ with $N-p\ge2$ and $\Omega(N-p)=j$, counting prime factors with multiplicity. Let $R_*(N)$ count the first primes for which $N-p$ is prime or equals $qr$ for primes $q<r$. Each first prime contributes at most once. The [quantitative theorem](Proof/AllEvenGRH.lean) gives

$$
R_1(N)+R_2(N)\ \ge\ R_*(N)\ >\ \frac{N}{1000 L^2}.
$$

The [exact count identity](Proof/Chen/Count/OmegaCount.lean) restores partners of the form $q^2$. Thus $N=p+q$ or $N=p+qr$, with equality of the two factors allowed. If there is no binary representation, the entire lower bound already counts distinct-factor products. See [`if_no_binary`](Proof/CheckCounts.lean).

The [zero hypothesis](Proof/Chen/GRH/CriticalStrip.lean) says that zeros in the open critical strip have real part $1/2$, both for $\zeta$ and for every primitive nonprincipal Dirichlet $L$-function. The theorem `SignedReflection.chen_statement` lists these two hypotheses explicitly. GRH is a premise of the implication checked by Lean.

## Where the spectral estimate enters

The [pointwise comparison](Proof/SpectralChen/Count/GlobalRows.lean) retains the full weight of a squarefree two-prime partner when both factors are above the marking interval, and half its weight when one is marked. This leaves a three-prime product as the first squarefree term requiring reflection. It supplies the third variable on which to take the character second moment.

For a unit target $c$ modulo $d$, let $H_d$ collect the short coefficients by unit class, let $C_\tau$ be convolution with one long window and let $\Pi$ project onto the constants. The coefficient at height $\tau$ is

$$
\left\langle C_\tau^2(I-\Pi)H_d,(I-\Pi)\delta_c\right\rangle
=\frac{1}{\varphi(d)}\sum_{\chi\ne\chi_0}\overline{\chi(c)}P_\chi R_\chi^2 .
$$

[Parseval](Proof/SpectralChen/Characters/GlobalCharacterPlancherel.lean) removes cross terms between different unit classes. [The fixed-modulus bound](Proof/SpectralChen/Characters/GlobalCharacterMellin.lean) keeps the exact nonprincipal energy before passing to the uniform spacing estimate. [Mellin integration](Proof/SpectralChen/Reflection/GlobalOrderedBound.lean) turns this into a bound on the reflected count. Section 10 of the paper compares it with taking absolute values in each short sum with the other parameters fixed.

## Verify the proof

Use [Lean 4.36.0](lean-toolchain), Git and Python 3.10 or later. The [Lake manifest](lake-manifest.json) fixes Mathlib and its dependencies. Run from the repository root with Elan available.

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel
```

Use `python3` in place of `python` where appropriate. The first command downloads the Lean dependencies and Mathlib cache. The second checks the source digests and import graph. The last compiles the project in import order, audits the declarations used by nine theorems, and replays their union in an empty Lean kernel environment. The final success line starts with `Kernel replay from empty environment passed`. The [verification guide](PROOF_MAP.md#verification) explains partial checks, offline builds and the axiom audit.

## Repository

| Path | Contents |
| --- | --- |
| [English](paper/characters.tex) · [中文](paper/characters-zh.tex) | TeX entry points, with parallel chapters under [en](paper/en/) and [zh](paper/zh/), a shared [layout](paper/layout.tex) and [bibliography](paper/references.tex) |
| [AllEvenGRH](Proof/AllEvenGRH.lean) · [CheckCounts](Proof/CheckCounts.lean) | Main implications, interval assembly, the multiplicity count and the binary-failure corollary |
| [SpectralChen](Proof/SpectralChen/) | Character and Mellin estimates, prime windows, reflected samples, signed comparison and its interval bounds |
| [Chen](Proof/Chen/) | GRH interfaces, finite bit certificates, arithmetic estimates, eight compact ranges, infinite range and cardinality lemmas |
| [Analytic sources](third-party/ATTRIBUTION.md) | Nine byte-pinned Lean modules, their authors, [notices](third-party/NOTICE) and [hashes](third-party/sources.json) |
| [Build driver](scripts/replay.py) · [Kernel replay](scripts/KernelReplay.lean) | Dependency discovery, compilation, axiom and proof checks |
| [Proof map](PROOF_MAP.md) · [Checksums](CHECKSUMS.sha256) | Paper-to-Lean index, verification details and SHA-256 list for the release |

To typeset the papers, run `tectonic --untrusted characters.tex` and `tectonic --untrusted characters-zh.tex` in [paper](paper/). The Chinese edition uses the Fandol fonts through `ctex`. Both PDFs are included.

[Cite this work](CITATION.cff) · [Apache License 2.0](LICENSE) · [Notice](NOTICE)

Developed in collaboration with GPT-6.3.
