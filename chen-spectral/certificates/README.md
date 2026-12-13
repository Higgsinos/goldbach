# Finite certificates

Run the suite from the repository root with Python 3.12 and the standard library. Keep assertions enabled by leaving `PYTHONOPTIMIZE` unset and omitting `-O` and `-OO`.

```sh
python -B certificates/run.py
```

The runner executes the scripts in the order below and stops at the first failed check. Each script can also be run directly with `python -B` followed by its path. After all six scripts succeed, `run.py` checks the count margin from each of the two sets of enclosures in §11 and the curvature, sign intervals and endpoint gain in §13.5. The second set of integral enclosures is proved in Lean. The Python runner checks the arithmetic of their substitution. Run times are approximate for CPython 3.12 on Windows. The rounding scales apply to local enclosures. All comparisons use integers or exact fractions, and decimal output is for display.

| Order | Script | Arithmetic and precision | Time |
| --- | --- | --- | --- |
| 1 | `verify_cross_moments.py` | Directed rounding on a `10^-12` grid, tangent parameters on a `1/8192` grid, and six strict intervals of width `10^-9`. | 7 s |
| 2 | `verify_absolute_mass.py` | Directed integer rounding at scale `10^12` and exact degree-five cubature with node denominator 24 and weight denominator 420. | 13 s |
| 3 | `verify_symmetric_witness.py` | Density terms rounded down at scale `2^25` and the affine weights rounded down using `2^30`. The seven equations and perturbations are checked over exact fractions. | 18 s |
| 4 | `verify_alternative_square.py` | The `10^-12` upper-enclosure grid and an upward integer square root. | 4 s |
| 5 | `verify_full_energy.py` | Directed square-root and quotient bounds at scale `10^12`, exact polynomial coefficients, and rational root bracket `(0.4333, 0.43334)`. | 2 s |
| 6 | `verify_spectral_geometry.py` | Exact integer and fraction checks, including verification of the directed `10^-12` density rounding. | 110 s |

The full suite takes about 2½ minutes.

## Checks by paper section

Section numbers follow the [English paper](../papers/en/full.tex).

- `verify_cross_moments.py` checks the six strict enclosure intervals in §10 and the endpoint upper bounds `0.08448049`, `0.04311362`, and `0.06925284`. It verifies the positive split margin and negative unsplit margin. In §11 it checks the shifted caps `0.12762` and `0.06926` used in the count and fixed-modulus margin, the `0.07460` cutoff, the `1/90` count coefficient, and the cost of charging the two-factor layer. It also checks the signed margin above `0.00162` and the margin after the absolute correction below `-0.00046` in §12. In §15 it checks the endpoint bound `M3^0 < 0.25283`, the shifted bound `M_odd > 0.07916`, and the cutoff margin below `-0.00134`.
- `verify_absolute_mass.py` checks the four bounds in §12. The row integral exceeds `0.03647`, the first three layers contribute more than `0.77190` to the square norm and less than `0.06549` to the clipped residual, and the upper layers save more than `0.21536`. These give a residual below `0.07823` and an endpoint absolute-mass lower bound above `0.00211`. The script also verifies all 126 cubature identities.
- `verify_symmetric_witness.py` checks the 154 groups, the seven moment equations, and all coefficient restrictions in §13. It bounds the first inverse column by `3000` for the inward perturbation and checks the independent seven-factor responses and row cost `34/33`.
- `verify_alternative_square.py` checks the third-layer and higher-layer costs below `0.14017` and `0.07020` in §13. Their sum is less than `0.21037`, below the additional square's length `11/50`.
- `verify_full_energy.py` checks the row bounds `0.0700 < m1 < 0.0984` and `m2 > 0.0352` in §14, and the variance upper bound `1.711` and full norm squared lower bound `1.72`. It also verifies the local polynomial identities and Jacobian determinant of absolute value `60` across the eight-factor example's 256 subsets.
- `verify_spectral_geometry.py` checks cell volumes, cutting planes, and vertex Gram entries on the meshes in §§10 and 13. It recomputes the residual Gram entries and checks the density minorant at all 479,700 interior nodes in §12. It also checks the third-layer affine, mixed, and quadratic moment formulas on the `D=500` and `D=720` meshes in §§10, 12, and 14.
