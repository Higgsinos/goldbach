# From the representation count to spectral inequalities

The [formula index](verification/equations.md) links the two languages and both editions to the Lean declarations. For the component estimates see [the ordinary tensor and Mellin inputs](verification/flow.md),
[the low logarithmic range](verification/early.md), [the reflection estimates](verification/frames.md)
and [the actual modulus bounds](verification/level.md). The proof starts at
[the public Lean statement](Proof/Second/Statement.lean). The [single-root graph](verification/main-root.tsv.gz)
records the transitive closure. The [selected paths](verification/main-summary.json) can be read as text.

## The theorem and its assumptions

Let $N$ be an even natural number, $N\ge4$. Suppose that every zero in
$0<\Re s<1$ of $\zeta(s)$, and of each $L(s,\chi)$ with $\chi$ a
primitive nonprincipal complex Dirichlet character of positive modulus,
has real part $1/2$. Then

```math
R_1(N)+R_2(N)>0,\qquad
 R_j(N)=\#\{p<N:p\text{ prime},\ N-p\ge2,\ \Omega(N-p)=j\}.
 \tag{R}
```

Here $\Omega$ includes multiplicity. Equivalently $N=p+q$ or
$N=p+qr$, where each displayed factor is prime and $q=r$ is allowed.
The quantitative conclusion in (R) is the integer lower bound one.
The critical-line assertions are quantified hypotheses of the theorems.

| Mathematical statement | Lean file and declaration |
|---|---|
| Critical strip, zeros and the two alternatives | `Second/Statement.lean`, `Second.all_even_chen` |
| Arithmetic function $\Omega$ and the actual two counts | `Second.all_even_omega` and `Second.layer_eq_omega` |
| Prime-factor lists and the disjunction | `Second/Layers.lean`, `Second.joint_layers` |
| Positive count with both critical-line hypotheses | `Second/AllEvenGRH.lean`, `Second.all_even_positive` |
| Binary certificate for $L=\log N<14$ | `Second.binary_small_positive`, `SignedReflection.FiniteBits.below14`, `SignedReflection.FiniteBits.single` |
| Exhaustion of the line at $14,56,4600$ | `Second/Combine.lean`, `Second.combine_ranges` |
| $14\le L<56$ | `Second.short_spectral_of_prices` |
| $56\le L<106$ | `Second.Flow.Compact.compact_mid_positive_of_reflection` with `Second.Frames.mid_reflected_fee` |
| $106\le L<4600$ | `Second.Flow.Compact.compact_high_positive` |
| $4600\le L$ | `Second.Flow.infinite_positive` |

File paths in this guide start at `Proof/`. All constants in the next two
sections have prefix `Second.Operators.` unless another namespace is given.

## The resolvent calculation

For a finite real vector $w$ write $D=\sum w_i^2$. On
$\mathbb R\oplus\mathbb R^I$ use the symmetric operator

```math
S_w=\begin{pmatrix}0&w^t\\w&0\end{pmatrix},\qquad
 \mathcal R(a,t;w)=\mathrm{tr}\big((aI+tS_w)^{-1}-a^{-1}I\big).
 \tag{P1}
```

For $D>0$ the vectors $(\pm\sqrt D,w)$ are orthogonal eigenvectors
with eigenvalues $\pm\sqrt D$. On their common orthogonal complement the
operator vanishes. For $D=0$ every entry is zero. Consequently the
positive-frequency square is $D$, while the sum including both signs
is $2D$. This distinction fixes the factor two in the trace.
For $a>0,\ t^2D<a^2$ the pencil is positive definite. Direct multiplication
using $S_w^3=D S_w$ gives

```math
(aI+tS_w)^{-1}=a^{-1}I-\frac{tS_w}{a^2-t^2D}
       +\frac{t^2 S_w^2}{a(a^2-t^2D)},\qquad
 \mathcal R(a,t;w)=\frac{2t^2D}{a(a^2-t^2D)}. \tag{P2}
```

The principal computation takes the inverse of a matrix. A second, exact
realization uses the vector with the single coordinate $\sqrt D$.
The two relative traces coincide even when their matrix sizes differ.

| Formula | File in `Second/Operators` and declarations |
|---|---|
| (P1), cubic relation and traces | `Polar.lean`, `star`, `powerMass`, `star_cube`, `star_trace`, `star_trace_sq` |
| Eigenvectors and zero space | `PolarSpectrum.lean`, `star_zero_of_mass_zero`, `star_positive_eigen`, `star_negative_eigen`, `star_orthogonal_decomposition` |
| Positive pencils | `Positive.lean`, `pencil_star_posDef`, `delta_pencil_posDef_of_pair`, `epsilon_pencil_posDef` |
| (P2) with the actual matrix inverse | `Pencil.lean`, `pencil`, `relative`, `inverse_formula`, `relative_formula` |
| Equality with the one-coordinate readout | `PairTrace.lean`, `star_read`, `radial_read`, `readC_eq`, `readB_eq` |

## Arithmetic coordinates

For a sampled prime $p$ put $m=N-p$. Split the *distinct* prime
divisors of $m$ at $\log q=Z,M,Y$ into the four intervals
$(-\infty,Z],(Z,M],(M,Y],(Y,\infty)$, with counts $K,\ell_C,\ell_B,\ell_H$.
These are `Second.Rows.K` and `ellC`, `ellB`, `ellH` in `Rows/Factors.lean`.
The factor count in (R) continues to include multiplicities.

* For the high-window construction take all primes $q\mid m$,
  $q\nmid N$, $Z<\log q\le T\le M$. Let
  $\psi(q)=2\pi\log(\log q/Z)/\log(T/Z)$ and
  $g(x)=2(\sin(x/2)+\sin(3x/2)/6)/\sqrt3$.
  The coordinates of $w$ are $g(\psi(q)-\psi(r))/\sqrt2$ on ordered
  pairs of these primes. The diagonal vanishes. The norm squared is
  `Second.Frequencies.activeSignal`. The second vector is empty.
* In a residue window $P$ the vector is one on
  $P_1\times P_2$ with $P_i=\{q\in P:q\equiv i\bmod 3\}$.
  Its norm squared is `Second.Rows.crossMass`. Each band uses its own
  actual window, which may be smaller than the band.
* Empty coordinates are available through `Second.Rows.zeroMode`.

This is a rank-at-most-two symmetric realization built on the space of
factor pairs. The singleton index in `Second.Frequencies.highMode`
represents its one possible positive eigenfrequency. There is no
approximation of a higher-rank spectrum. In particular multiplication by
a function that changes sign preserves the equality.

| From divisors to coordinates | File and declaration |
|---|---|
| Window, phases, skew function | `Second/Frequencies/Windows.lean`, `trueWindow`, `rotation`, `Second.Frequencies.skew` |
| Support, cap and the one- and two-factor cases | `Second/Frequencies/Coordinates.lean`, `active_subset`, `activeSignal_small`, `activeSignal_two`, `activeSignal_cap`, `highMode` |
| Actual paired residue classes | `Second/Rows/Residues.lean`, `residueMode` and `Second/Rows/ResidueRows.lean` |
| Exact squared norms | `Signals.lean`, `squareMass_highVector`, `highSample_DC_eq_squareMass`, `highSample_DB_zero`, `residueSample_DC_eq_squareMass`, `residueSample_DB_eq_squareMass` |
| Equality of the complete responses for arbitrary height | `Realization.lean`, `highSample_value_eq`, `residueSample_value_eq` |
| Matrix readings in the main proof | `Second/Rows/Geometry.lean`, `Second.Rows.ModeRow.EC`, `EB`, `EC_eval`, `EB_eval` |

The source of the scalar evaluations is (P2). Writing $c_\pm=1/2\pm\theta$,
$\delta^2=8\theta/(1+4\theta)$, $\epsilon^2=\theta/(1-\theta)$,
one uses $D_C=\sum_j D_j$, $D_B=\|w_B\|^2$ and

```math
E_C=c_+\ell_C-2c_+\sum_j\mathcal R(2,\delta;w_j),\qquad
 E_B=c_-\ell_B+c_-\mathcal R(1,\epsilon;w_B).\tag{P3}
```

The caps $\delta^2D_C\le0.896$, $\epsilon^2D_B\le0.0055$
keep both denominators strictly positive. In `Second.Rows.ModeRow`
the bounds are fields, with proofs supplied by the constructors above.
The external statement quantifies over no such fields.

## The local inequality and the two-factor allowance

Here short names refer to `Second.Rows`. Define $c(q)=c_+,c_-,0$
in the last three bands, respectively, and
$E_\square=\sum_{q^2\mid m,\ \log q>Z}(1-c(q))$. Put $s=hK$,

```math
F(s)=\frac{1-s}{1+16s(s-1)(s-1/2)^2},\quad
 V(s)=\frac{1-s^2/16}{(1+s^2)(1+4s^2)(1+9s^2)},\qquad
 R=F(s)-V(s)(E_C+E_B+E_\square). \tag{R1}
```

The normalization $B_*>0$ belongs to the cell, $w(x)=x(1-x)$, and

```math
\langle f\rangle=B_*^{-1}\!\!\sum_{p\in\mathcal P_N}\log p\,w(p/N) f(p),
\quad\mathcal P_N=\{53<p<N:p\text{ prime},\ p\nmid N,\ N-p\ge2\}.
```

For $x=m/N$ the reflected weight is
$v_p=w(x)(b-x-x^2/2-x^3/3-x^4/4)$.
Write $J=c_+\ell_C+c_-\ell_B+E_\square$, $\kappa=c_+\delta^2/2$.
The response is estimated on the *same* sample by

```math
\langle R\rangle\ \ge\ \langle F\rangle-\langle JV\rangle+
 \kappa\langle D_CF\rangle-\frac{503\theta}{500}
 \left(\langle D_BV\rangle+\frac{\langle D_B\rangle}{576h^4}\right).
 \tag{R2}
```

The final term controls the sign change of $V$ at positive integer
$K$. The exact operator identities precede this lower estimate.

When $\Omega(m)\ge3$, a positive response forces $m$ squarefree, $K=0$
and the band pattern $CHH,BHH,HHH$ or $BBH$. Count ordered occurrences
by $f_3=2,2,6,0$ and $g_3=0,0,0,2$, respectively, and zero elsewhere.
Set $F_3=\sum_{p\in\mathcal P_N}v_p f_3/(4 B_*)$,
$G_3=\sum_{p\in\mathcal P_N}v_p g_3/(6 B_*)$.
On *every* legal row the upper bound on the weighted response is $L/4$.
On the other rows the four prices just given suffice. Summing yields

```math
\langle R\rangle-(1+2\theta)F_3-6\theta G_3
       \le \frac{L}{4B_*}\big(R_1(N)+R_2(N)\big). \tag{R3}
```

The restriction to $\Omega\ge3$ is essential. Two distinct primes in
$HH$ have response one and both prices zero. For $BH$ the response
is $c_+$ with both prices again zero. Moving either configuration
to the side charged only by triples invalidates the pointwise estimate.
A square of a prime belongs to the second legal layer even if its
individual response is zero. Extending the legal count to all primes
only increases the right hand side.

| Formula or step | Lean declaration |
|---|---|
| (R1) and square coordinate | `lowF`, `lowV`, `response`, `squareCoordinates`, `squareTrace`, `ModeRow.value` |
| (R2) | `ModeRow.lower_value`, `Cell.lower_observed` |
| Actual sample and valuation | `sample`, `sample_coprime`, `weight`, `reflectedWeight`, `legalRows_card` |
| Positive configurations for $\Omega\ge3$ | `ModeRow.positive_illegal`, `row_price`, `fOrders`, `gOrders` in `Classification.lean` |
| The two uncharged configurations | `ModeRow.two_high_factors`, `ModeRow.one_middle_factor` in `Second/Operators/TwoFactors.lean` |
| (R3) and the return to (R) | `Cell.comparison`, `Cell.positive_count`, `Cell.short_positive_count` |
| Transfer from the extended von Mangoldt sample | `true_star_error`, `normalized_restoration_bound` in `CommonTransfer.lean`, `Cell.diagonal_restore`, `Cell.pair_restore_lower`, `Cell.pair_restore_upper` in `Assembly.lean` |

The statements in `Second.Checks` about alternative realizations, the
two legal configurations and signed numerical comparisons are audited
as companion results. The proof of (R) is traced from the single root
`Second.all_even_chen`, separately from these checks.
