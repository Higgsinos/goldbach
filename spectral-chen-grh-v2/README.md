# Resolvents and character spectra for Chen representations under GRH

**Zhe Wei**

Assume the Riemann hypothesis for the zeta function and GRH for every primitive nonprincipal Dirichlet character. For **every even integer $N\ge 4$**, the formalized theorem gives

$$
N=p+q \qquad\text{or}\qquad N=p+qr, \qquad p,q,r\text{ prime}.
$$

The second alternative includes $q=r$. In the notation of the two factor-counting layers, the conclusion is $R_1(N)+R_2(N)>0$.

[Theorem statements](Proof/Second/Statement.lean) · [Assembly by range](Proof/Second/AllEvenGRH.lean) · [Verification entries](Proof/Second/Checks.lean)

The argument evaluates a resolvent on coordinates built from the actual prime factors of $N-p$. A tensor Fourier expansion transfers the response to progression sums. On reflected triples the full unit group supplies the character basis, and the primitive conductor enters the analytic estimate. Finite certificates and a uniform bound on the half-line complete the count.

## Lean verification

This source edition contains 1,177 project modules. The full compilation and axiom scan have passed. Independent kernel replay is in progress. The two zero hypotheses appear explicitly in [`Second.all_even_chen`](Proof/Second/Statement.lean).

Using Lean 4.36.0 and the pinned Mathlib checkout, run from this directory

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel
```

For an existing Mathlib build, pass `--mathlib PATH`. The replay tool checks the declaration graph of the main theorem separately from the union of the verification entries.

[License](LICENSE) · [Source attribution](third-party/ATTRIBUTION.md)
