# How the argument developed

The mathematical question is whether the two layers of the count can both be empty at a fixed even integer. A proof may retain a prime partner, a product of two distinct primes or a prime square. These alternatives make different demands on a local statistic.

## 1. Three roles of spectral analysis

It helps to distinguish three uses of the word *spectral*. In this account a proof step is classified by the estimate it supplies.

| Role | Typical operation | What it establishes |
|---|---|---|
| Coordinates | Expand a finite quadratic form in an orthogonal basis | An identity and its equality cases |
| Arithmetic input | Estimate a Dirichlet transform with the zero spectrum, or project a prime sum onto characters | An inequality on the actual arithmetic sequence |
| Comparison determining the sign | Change the response on a factor configuration or bound the joint signed sum by an operator estimate | A strict margin in a sufficient inequality for the count |

A broad analytic use of *spectrum* includes the critical zeros in an explicit formula. The narrower finite-dimensional use here specifies the space, operator, vectors and normalisation. These roles can occur at different places in the same argument. A Fourier identity followed only by nonnegativity can have exactly the same content as a scalar Cauchy inequality. To measure an arithmetic gain one must hold the other estimates fixed.

## 2. From a weighted count to a local operator

An initial construction used signed comparisons on divisibility classes. It gave a lower estimate for the ordinary prime sample and an upper estimate for three-factor reflections. Its advantage was a common normalisation. The weakness for understanding the mechanism was that a comparison of upper and lower envelopes already supplied the direction of the decisive inequality.

The first all-even treatment used complete character projections on the reflected sample. For a prime sum $P_\chi=\sum_q z_q\chi(q)$ one has

$$
\frac1{\varphi(d)}\sum_{\chi\bmod d}|P_\chi|^2
=\sum_{a\in(\mathbb Z/d\mathbb Z)^\times}
   \left|\sum_{q\equiv a\bmod d} z_q\right|^2 .
$$

Here the unit group belongs to $d$, even when the analytic bound for an individual summand uses an inducing character of conductor $f\mid d$. Reducing the ambient group to $f$ too early changes the collision count. The earlier comparison on divisibility classes remained in the ordinary sample. Its quantitative lower bound belongs to that construction.

In the present proof the starting point is the exact representation count. Write $m=N-p$, and partition its prime factors by logarithmic size. To each pair vector $u$ associate the real symmetric matrix

$$
S_u=\begin{pmatrix}0&u^{\mathsf T}\\ u&0\end{pmatrix},\qquad D=\|u\|^2.
$$

The identities $S_u^3=DS_u$ and $\operatorname{tr}(S_u^2)=2D$ imply, for $a>0$ and $t^2D<a^2$,

$$
\operatorname{tr}\big((aI+tS_u)^{-1}-a^{-1}I\big)
=\frac{2t^2D}{a(a^2-t^2D)}.
$$

The matrix has one pair of nonzero eigenvalues when $D>0$. The relative trace cancels the unused zero eigenspace. A single coordinate with squared frequency $D$ is therefore exact for this operator, including the case $D=0$. In particular this equality does not change direction when multiplied by the low-frequency function $V$, whose sign changes. See the [operator identities](Proof/Second/Operators/) and [actual arithmetic coordinates](Proof/Second/Frequencies/).

## 3. What two factors buy

Write $B,H$ for the last two bands, and take distinct factors. With no low coordinate the response equals one on $HH$ and $1/2+\theta$ on $BH$. Both triple terms vanish. Either example rules out the same pointwise comparison with only a prime indicator on its right. The square term deals with repetitions independently. The true sample inequality is

$$
\langle\mathcal R\rangle-(1+2\theta)F_3-6\theta G_3
\le \frac{\log N}{4B_*}\big(R_1(N)+R_2(N)\big).
$$

It follows by classifying the positive responses with at least three prime factors and then summing over first primes. Four triple configurations remain. The ordered multiplicities are computed before the reflection estimates are applied. See [the classification](Proof/Second/Rows/Classification.lean), [the two legal configurations](Proof/Second/Operators/TwoFactors.lean) and [the joint comparison](PROOF_MAP.md).

## 4. A lower estimate on the real prime sample

For each eligible low prime $q$ use the two values $1$ and $-1/(q-2)$ of the centred divisibility coordinate. Their tensor products give the basis for the mean response. A reference product fixes the scale $B_*$. The coefficients of interest are those of the actual prime and prime-power samples. In the region of admissible moduli, character orthogonality and critical-line estimates bound those coefficients. The change of amplitude in the tensor space gives a contraction when a coordinate is transferred. Tracking the two signs separately preserves this contraction in the estimate of the final scalar moment.

On the last interval the pair vector has entries proportional to a trigonometric function of the difference of two logarithmic phases. The square of this function uses only the constant mode and three nonconstant harmonics. The resulting energy estimate is summed against progressions with the actual product modulus $qr$. The argument gives a uniform inequality for the finite sample at each $N$ on that half-line.

## 5. Reflection and a fixed-parameter comparison

The reflected sample retains the prime constraint in $p+qrs=N$. One can majorise the corresponding set of rows by a positive quadratic form. The off-diagonal entries at a given modulus are controlled on the complete character group. The two long factors carry Mellin multipliers. Their analytic bounds keep track of the primitive conductors and missing Euler factors. The finite arithmetic and the Hilbert–Schmidt bound control different parts of this same matrix.

Two tests isolate spectral information that affects the sign. Both compare a single prescribed change with the original sufficient inequality.

- At the second lower cell the signed estimate has numerator $524473779$ on the scale $10^{10}$. Taking absolute values of the eight blocks too soon forces a numerator of at least $597054772$. For $f$ equal to either integer the margin is

$$
1-0.00230-\frac{18856952482+2f}{2\cdot10^{10}} .
$$

It is $0.002404998$ in the first calculation and at most $-0.0048531013$ in the second. This comparison uses a subset of the nonnegative convolution in the weakened calculation, so the latter inequality is one-sided.

- On $122.25\le\log N<122.5$, keep the actual state through step 249, the reflected term and the final thresholds fixed. Replacing the attenuation by one from steps 250 through 364 and at the terminal step changes a margin above $418$ parts per million into one below $-200$ parts per million.

The [low formula](Proof/Second/Early/LowAblation.lean) and [higher formula](Proof/Second/Sensitivity.lean) are verified separately from the main root. The effects refer to these estimates, with their specified normalisations. The positive inequalities used in the theorem are traced directly from the main proof in the [declaration index](verification/equations.md).

## 6. Closing the line

The proof combines a finite calculation at $4\le N\le1\,210\,000$, three lower families, compact intervals and a uniform final estimate. The final interval starts at $\log N=4600$, where with $\theta=0.001675$ the lower margin is

$$
1-0.000616-0.8005-12\cdot10^{-20}
 -(1+2\theta)\,0.190-6\theta\,0.25>0.0057.
$$

The shared endpoint argument uses a finite computation for the first part and intervals closed on the left for the remainder. Every instance has a positive joint count. The formal result is conditional on the two stated zero hypotheses and includes prime squares.
