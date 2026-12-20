# Reflected-row inequalities and their Lean realization

All logarithmic cell endpoints in this note are natural logarithms. Write `L = log N`, `a ≤ L ≤ b`, `z = exp Z`, and `X = N/6`. The reference mass of the actual row cell is `B* = X V(N,z)`, where `V` has the prime divisors of `N` removed. The statements below concern the F₃ reflected row, with G₃ also treated on the half-line. The final positivity of the ordinary sum and the common finite small-end certificate are separate parts of the theorem.

The source paths below are relative to `Proof`. The formulas are stated with the same normalization as the Lean targets. The finite row bounds are universally quantified over the cells and actual integers belonging to them. A finite check of the row's parameters therefore applies to a whole logarithmic interval.

## 1. The actual prime-product measure

Let `i=(q,r,s)` run over the finite product `sample N` of the allowed ordered prime windows. The integer `n(i)=qrs` is reflected to `N-qrs`. For the symmetric long windows the density is the corrected nonnegative polynomial weight `density N i` of the original window, with scaling `b/4` and both long-window shoulders. Define

```math
S_U=\{i\in\mathrm{sample}(N): N-qrs\text{ is prime},\ N-qrs>U\},\qquad
w_i=\frac{\mathrm{density}(N,i)}{\alpha X}\,\mathbf1_{(N-qrs,K)=1}.
```

For fixed base modulus `K`, the principal base coefficient is `α=baseAlpha s N`, with `K=level s`. Every selected reflected prime is a unit at each base prime when the selected prime exceeds those base primes. Hence

```math
L_N(\mathrm{reflectedPrime}_U)=\alpha X\sum_{i\in S_U} w_i.
```

The weighted actual F₃ row is bounded by

```math
F_3(N)\leq \frac{bU+L_N(\mathrm{reflectedPrime}_U)}{B^*}.
```

For the G₃ half-line frame the ordered product uses a short medium-factor window and two distinct long windows, with scale `b/6`. The same endpoint charge `bU/B*` applies to its true reflected mass. Both inequalities use actual factor multisets and enumerate all permissible ordered tuples, including repetitions. The upper shoulders contain the full necessary plateau. These are finite arithmetic identities and nonnegative measure comparisons. The row cover and weight identity are established before character expansions.

| Formula or construction | Lean source and theorem |
|---|---|
| Prime filter, masked density, symmetric product mass | `Second/Frames/Ordered.lean:15–58`, `reflectedPrime`, `trueRows`, `maskedWeight`, `reflected_mass` |
| Symmetric actual row, plateau and endpoint | `Second/Rows/Reflection.lean:101–119`, `frame_weight_eq`, `F₃_frame`, and the preceding `f_cover` |
| Asymmetric rectangle and actual row | `Second/Frames/AsymFrame.lean`, `Second/Frames/AsymPhysical.lean`, `Second/Rows/ReflectionG.lean:73`, `G₃_frame` |

## 2. Exact real Gram matrix and its dual inequality

Use the complete set J of squarefree labels `d` composed of primes `p≥3`, `p∤KN` and with product `level d≤U`. For each prime and column put

```math
h_p=(p-2)^{-1/2},\quad
u_p(N,n)=h_p\bigl(\mathbf1_{p\nmid n}-(p-1)\mathbf1_{p\mid N-n}\bigr),\quad
h_d=\prod_{p\in d}h_p,\quad u_d(i)=\prod_{p\in d}u_p(N,n(i)).
```

The local value `u_p` is called `localColumn` and `u_d` is called `column`. Define the actual Gram matrix, synthesis map and moments by

```math
\Gamma_{de}=\sum_i w_i u_d(i)u_e(i),\quad (Tv)(i)=\sum_{d\in J}v_d u_d(i),\quad
m_d(s)=\sum_i w_i s(i)u_d(i).
```

The diagonal principal mass satisfies `0≤P_d≤M`. If `A_de` is a nonnegative symmetric entry majorant, with `|Γ_de−δ_de P_d|≤A_de`, put

```math
B_d=h_d^{-1}\sum_{e\in J} A_{de}h_e,\quad D_d=M+B_d,\quad G=\sum_{d\in J}h_d^2,\quad
\bar B=G^{-1}\sum_d h_d^2B_d.
```

The pair inequality `2|v_d v_e|≤(h_e/h_d)v_d²+(h_d/h_e)v_e²` gives `||Tv||_w²≤Σ D_d v_d²` for every real vector. Its dual estimate is

```math
\sum_{d\in J}\frac{m_d(s)^2}{D_d}\leq\sum_iw_i s(i)^2.\tag{1}
```

Lean substitutes the actual coefficient vector `v_d=m_d(s)/D_d` into the quadratic-form inequality and expands `Σ w_i(s(i)−Tv(i))²≥0`. For the selected signal `s=1_{S_U}` let `y=Σ_{i∈S_U}w_i` and `θ_d` be the deleted-column fraction of this mass. Then `m_d(s)=y h_d(1−θ_d)` and `Σ w_i s(i)^2=y`. The deletion injection gives `Σ h_d² θ_d≤Gε`. For the symmetric middle window `ε=1/(z−1)`, for the asymmetric high window `ε=3/(z−1)`, and for the early window with all label primes below z, `ε=0`.

The diagonal readout of (1) is

```math
y\leq\frac{M+\bar B}{G[1-2\epsilon(1+\bar B/M)]}\tag{2}
```

when its denominator is positive. The reciprocal-diagonal proof first gives `Σ h_d²/(M+B_d)≥G/(M+bar B)` and subtracts `2Gε/M` from this inverse mass. In the high range the Hilbert–Schmidt alternative uses `Σ A_de²≤δ²`, which bounds `||T v||_w²≤(M+δ)Σv_d²`. The uniform dual Bessel bound and Cauchy–Schwarz with the actual omissions give

```math
y\leq\frac{M+\delta}{G(1-\epsilon)^2}.\tag{3}
```

| Formula or construction | Lean source and theorem |
|---|---|
| Complete labels, local factors, positivity and actual deletion | `Second/Frames/Columns.lean:12–28`, `eligible`, `labels`, `localH`, `localColumn`, `column`; `column_loss_one`; `Second/Frames/Ordered.lean`, `one_short_loss`, `loss_ordered` |
| Weighted operators and entry majorant | `Second/Frames/Gram.lean:14–23`, `synth`, `moment`, `energy`, `gram`; `:82` `diagonal_gram`; `:152` `bessel_diagonal` |
| True signal and omissions | `Second/Frames/Physical.lean:66–196`, `actualSignal`, `energy_signal`, `moment_signal`, `sum_badMass`, `physical_diagonal_bound` |
| Diagonal inverse estimate (2) | `Second/Frames/Inverse.lean:15,44,79`, `inverse_diagonal`, `inverse_mass_lower`, `indicator_bound`; `Second/Frames/OrderedPhysicalDiagonal.lean:16`, `ordered_physical_diagonal` |
| Uniform Hilbert–Schmidt and bound (3) | `Second/Frames/HilbertSchmidt.lean`, `hilbertSchmidt_gram`, `bessel_uniform`; `Second/Frames/UniformPhysical.lean:11,49`, `uniform_indicator_bound`, `physical_uniform_bound` |

## 3. Character expansion and the real Mellin integral

For `p∤N`, the local real column has a multiplicative character expansion over all unit characters at p, extended by zero at nonunits. Its principal coefficient is 0, and its nonprincipal coefficients are `−χ(N)⁻¹/√(p−2)`. Its square has principal coefficient 1 and nonprincipal coefficients `(p−3)/(p−2) χ(N)⁻¹`. Let `ℓ=level(d∪e)`. By the CRT the product column lies in the full character group at ℓ. The base mask has a separate exact character expansion at K, with principal coefficient α. The joint expansion is at the actual modulus `Kℓ`. The all-principal term contributes `δ_de P_d`, including the true unit loss on the diagonal. The remaining terms are bounded by their actual character moments, with the single-prime column factor

```math
\mathrm{singleWeight}(d,e)=\prod_{p\in d\triangle e}(p-2)^{-1/2}.
```

The complete unit-group product is essential here. Induced characters can be replaced by their primitive characters only on the long prime supports proved coprime to the complete modulus. Their conductor divides the product of the active base primes and ℓ, and a nonprincipal product has conductor greater than one. Principal and nonprincipal terms are separated before applying T5. The first/short prime is allowed to be a nonunit and its diagonal unit indicator is retained in Parseval.

In each character mode, the Mellin coefficient of the ordered triple is the short transform times the two long transforms times the common window transform. The symmetric case has two identical long transforms. For base factor h and `ℓ` as above the full modulus is `hℓ`, and the T5 estimate uses primitive conductors `f | hℓ`, `f>1`,

```math
|L_\chi(\tau)|\leq B+J\log(f(4+|\tau|)).
```

The short-window collision moment is bounded at that same full modulus by `σ+β exp(b−2Y)/(hℓ)`. The grouped Cauchy–Schwarz estimate uses the second and fourth moments of the true primitive conductors of base characters rather than assigning every base character the largest conductor. Write `P(C,J)=0.259 C²+1.296 CJ+1.884 J²`. The integrated Mellin kernel majorant T8 supplies `√N P(C,J)`, and the grouped additional variance contributes `0.259 max(0,R₄−R₂²)`. T9 supplies the factor `sqrt(σ+β exp(b−2Y)/(hℓ))`. The interchange of the sum of actual triple weights and the Mellin integral uses finite sums and integrability of every weighted term. The complete character sums are interchanged with the same finite arithmetic sum before estimating their moments. Neither interchange requires a prime-counting bound on the full modulus.

| Formula or construction | Lean source and theorem |
|---|---|
| Local column's first and squared spectra; principal coefficients | `Second/Frames/LocalSpectrum.lean:17–89`, `firstCoeff`, `squareCoeff`, `firstCoeff_principal`, `squareCoeff_principal`, `unitColumn_expansion`, `unitColumn_square_expansion` |
| Complete CRT, tensor and actual principal value | `Second/Frames/CRT.lean`, `toCharacter_eval`, `completeCharacters`; `TensorSpectrum.lean`, `tensor_principal_coeff`, `tensor_expansion`; `JointGram.lean:39,81`, `joint_gram_expansion`, `joint_principal_value`; `WeightedJoint.lean:65`, `joint_nonprincipal_weighted` |
| True base mask, conductor and complete block characters | `Second/Frames/BaseTensor.lean`, `baseAlpha`, `baseTensorCoeff_principal`; `ConductorBlocks.lean`, `toCharacter_conductor_dvd`, `activeConductor_dvd`, `lift_conductor_dvd`; `PairCharacters.lean`, `complete_pair_sum`; `BlockJoint.lean`, `complete_joint_block`; `BaseMoments15.lean`, `base_moment3`, `base_moment15` |
| Finite-to-integral exchange and product identity | `Second/Frames/MellinSource.lean:36,41,55`, `complex_integrable`, `complex_mellin`, `complexIntegrand_char`; `AsymSource.lean`, `integrand_integrable`, `inversion`, `integrand_twisted` |
| Finite group moment, T8–T9 grouped and asymmetric versions | `Second/Frames/GroupedPairBound.lean:44`, `complete_group_price`; `GroupedSource.lean:85,107`, `grouped_energy`, `grouped_T8_T9`; `AsymInduced.lean:105`, `T8_T9_all` |
| Independent analytic inputs | `SpectralChen/Reflection/GlobalOrderedMoment.lean:10,69`, `price`, `T8`; `GlobalOrderedTransform.lean`, `T8_kernel`, `kernel_energy`; `GlobalOrderedPrime.lean`, `weighted_error`; `GlobalOrderedFinite.lean:85`, `finite_T5`; `GlobalOrderedGRH.lean:12`, `infinite_T5`; `Conjectures/Goldbach/GmSmoothedExplicitFormula.lean` and `GmDirichletZeroCount.lean` |

The explicit formula and primitive zero-count results used here are estimates for weighted character sums. The actual principal mass M is bounded independently by reciprocal-prime estimates and kernel quadrature. They do not assert a count of reflected primes.

## 4. Finite reflected-row certificates

### 4.1. From 29.125 to 5411/128 (approximately 42.2734375)

The base is `{3,5,7,11}`, of modulus 1155. Put `W=floor(exp Z)<221` and `U≤W`. The admissible labels are empty or singleton because the smallest possible product of two nonbase primes is 13·17=221. Their trace is `1+Σ_{p≤U, eligible} 1/(p−2)`. No physical column is lost on the prime triples, since `U≤z`. The base-character costs can be grouped over all base subsets t with `h=level(blockPrimes t)`. The actual T5/T9 term is

```math
C(\ell)=\sum_t b_t\varphi(h)\sqrt{\sigma+\beta e^{b-2Y}/(h\ell)}
 \left[P(R_{2,t}+J\log\ell,J)+0.259\max(0,R_{4,t}-R_{2,t}^2)\right].
```

For the full eligible prefix P, let `g_p=(p−1)/(p−2)`. The two-column sum is controlled by

```math
E=C(1)+3\sum_p g_p C(p)+\sum_p\sum_{q\neq p}g_pg_q C(pq).
```

This is the actual diagonal‐mean majorant after a finite change in order of summation. The normalized price is at most

```math
10^{-7}+\frac{\prod_{11<p\leq W}(1+1/(p-2))}{1+\sum_{11<p\leq U}1/(p-2)}
\left(M+\tfrac32 b e^{-a/2} E\right).
```

All p in these products and sums are prime. The rational data use cell endpoints in units of 1/400 and Z,Y in units of 1/16. The group data include the true second/fourth conductor moments and directed upper evaluations of logarithms, square roots, and exponentials. The 106 late rows match the source rows and ordinary row keys exactly. The endpoint `bW/B*` is bounded by `10⁻⁷` separately. The final fee is in units `10⁻¹⁰`.

- `Second/Frames/ShortGram.lean:34,51,214,324,391`, `short_no_lost`, `ordered_physical_no_loss`, `fullBlockCost`, `full_joint_bound`, `shortRatio`, `shortBase_level`.
- `Second/Frames/ShortActual.lean:18,58,206,307,451`, `shortEnergy`, `short_pair_sum`, `shortRatio_alpha`, `short_actual_reflection`, `short_source_reflected`. The latter calls the independent `Micro.high_cost`, `Micro.T5'` and `Micro.T9` on the same cell.
- `Second/Frames/ShortFinal.lean:393,460,510`, `shortEnergy_read`, `shortRatio_read`, `short_reflected_read`; `Second/Early/ShortBesselCertified.lean:24`, `ShortBesselRows.checked`; `Second/Early/ShortBesselKeys.lean:22,36`, `for_actual_row`, `for_source`.
- `Second/ComposeEarly.lean`, `short_spectral_of_prices`, and the closed early adapter select this fee on the late rows. The earlier modulo-105 readout for the rows below 29.125 belongs to `Second/Early/LowCoverage.lean`.

### 4.2. From 5411/128 to 56, and from 56 to 76

The base becomes `{3,5}`, of modulus 15, and the complete column labels have product at most U. The joint character modulus is `15ℓ`; the weighted base expansion permits two separate complete blocks at actual moduli `3ℓ` and `15ℓ`. Their conductor moments include the multiplicities `(1,1)` at conductors 1 and 3, and `(1,1,3,3)` at conductors 1,3,5,15. With `w=b−2Y` the Gram entry is bounded by

```math
A_{de}=\mathrm{singleWeight}(d,e)\frac{3b}{2}e^{-a/2}\varphi(\ell)
 \left[\frac43 P_3(\log\ell)\sqrt{\sigma+\beta e^w/(3\ell)}+
       \frac83 P_{15}(\log\ell)\sqrt{\sigma+\beta e^w/(15\ell)}\right],
```

where `P_h(x)=P(R_{2,h}+Jx,J)+0.259 max(0,R_{4,h}−R_{2,h}²)` with `R_{2,h},R_{4,h}` the two base-moment parameters. The diagonal-mean estimate splits the pair `d,e` into intersection and disjoint remainders `g,j,k`; its positive majorant can be summed over a larger triple set with `level(g)level(j)≤U`, `level(g)level(k)≤U`. Writing `φWeight(d)=φ(level d)∏_{p∈d}1/(p−2)`, this changes the numerator to a sum of three φWeights times the split majorant at `level(g)level(j)level(k)`. The two square-root components separate into a polynomial of degree two in log of the product, with or without a factor `1/sqrt(level(g)level(j)level(k))`. The quotient grouping and positive moment prefix certificates evaluate this enlarged triple sum, preserving the cutoff tests as verified integer bounds. In particular sums are finite rather than an interchange of two conditionally convergent series.

- `Second/Frames/MiddleMatrix.lean:17–24`, `middleP`, `middleGramMajor`, `middle_joint_bound`; `MiddleDelta.lean:71`, `middle_mean_bound`; `MiddleTriple.lean:35`, `phiWeight_split_bound`; `MiddleMomentDelta.lean:46,101`, `integer_triple_mode`, `middleDelta_moments`.
- Prefix/cutoff evaluation uses `Second/Frames/MiddlePrefix.lean:64`, `midPrefix_read`; `MiddleQuotientRead.lean:12,62`, `QuotientBlock.price_read`, `quotientTriple_price`; `MiddleFourModes.lean`, `scalar3_read`; `MiddleExactRead.lean:48`, `delta_read`. Both full and inverse-square-root modes are checked, each with and without omitting 7; the divisor-cut bound then restores the correct actual active module. `MiddleExactTicket.lean:61–75` defines `deltaLoss`, `gramFee`, `T`, `endpoint`, and `finalFee`.
- Principal and short mass are from `Second/Frames/MiddleSource.lean`, `MiddleSourceRow.principal_and_short`, using the independently valid S45 and S06–S08 principal cell kernels or the sharpened kernel in `MiddlePrincipal.lean:64`, `middle_principal_mass`. `primitive_inputs` selects T5/T9 on the exact cell. It looks up the combined S06/S07/S08 long table; the row-matching support is not restricted to S08.

Let `G₀` be the certified lower column trace, `D` the certified upper mean error (`gramFee`), and `V₀≤V(1,z)` the certified principal product (see `MiddleVRead.lean:18`, `middleV_read`). The common numerical core is

```math
T=\frac{3(M+D)}{8 V_0G_0\,[1-2\epsilon(1+D/M)]},\qquad
 e_0=6bUe^{-a}/V_0,\qquad d_0=(b/Z)\epsilon.
```

Here ε is replaced upward by the directed rational `cutFactor`. For rows ending at or before 67 the final fee is `e₀+T`, plus the actual inactive-divisor credit `½ Σ_{p|N, Z<log p≤Y} 1/(p−1)`, which is also removed from the ordinary price. For later rows the fee is `e₀+T/(1−d₀)` and no such credit is used. The two cases are verified in `Second/Frames/MiddleNormalize.lean`, `middle_alpha_normalization`, `middle_trace_ratio`, `tailLoss_le_credit`, and in `MiddleExactFinal.lean:15`, `ExactMiddleRow.exact_reflected_row`.

The actual all-row bridge is `Second/Frames/MiddleExactAdapter.lean:22`, `ExactMiddleRow.reflected_row`. For 5411/128–56 the certificate uses the checked low exact rows (`MiddleExactAll0`) and `MiddleLowCoverage.lean:15,19`, `forty_exact_lookup`, `forty_reflected_fee`. These match every ordinary row and give its fee in units `10⁻¹²` plus the verified premium `0.0025` and the same inactive-divisor credit. For 56–76 the higher checked exact rows (`MiddleExactAll1` with `MiddlePrefixHigh`) are matched to the `MidFee` data in units `10⁻⁹` in `MiddleMidCoverage.lean:16,21`, `middle_exact_lookup`, `mid_reflected_fee`.

### 4.3. From 76 to 106

The physical measure, moduli, grouped T5/T9 and diagonal Gram are unchanged from the immediately preceding middle range. Direct prefix computation is replaced by analytic upper bounds on the same positive triple sum. Let `u=log U`. The ordinary and inverse-square-root moments are bounded by the two explicit polynomials `moment0` and `moment1` in `u`, `exp(-u/2)` and the constant coefficients in `TailMiddleRow`. The lower trace used by the rational row checker is

```math
G_0=\frac4{15}\left[1.0645(u+2.05)-32\cdot1.36 e^{-u/2}\right]
```

with directed lower u and upper exponential factor. The analytic triple price combines the two modes with exponential factors `exp(2u-a/2)` and `exp(u+(b-2Y-a)/2)`; the factor 2.472 accommodates the actual omitted-column product. The rational `deltaLoss` divided by the lower trace gives the error price D in the same T formula and endpoint e₀. All these constants appear in `Second/Frames/MiddleTailAdapter.lean:45–75`, `G0`, `moment0`, `moment1`, `decay0`, `decay1`, `deltaLoss`, `finalFee`. Their arithmetic estimates are established in `MiddleTailCore.lean:699,733,804,858`, `tailMoment_full`, `tailMoment_half`, `triple_mode_tail`, `middleDelta_tail`. The asymptotic estimate is for the positive squarefree label sums; it does not bound a prime progression at modulus U².

The 120 tail rows are checked by `MiddleTailAll`. `MiddleTailAdapter.lean:350,496` gives `TailMiddleRow.tail_reflected_row`, `TailMiddleRow.reflected_row` using the real principal and primitive inputs. The same `MiddleMidCoverage.lean:21` bridge matches the ordinary `MidFee` row, with the analytic tail selected for `lo≥76*128`.

### 4.4. From 106 to 4600

The base is again 15 and `U=floor(exp(H/2))≥16000000`, so the radical of two labels is at most U². This range uses two separate real long transforms, in `AsymFrame.shortLong`, and a uniform Hilbert–Schmidt bound (3). With `x=level(d∪e)/U²`,

```math
A_{de}=A\,\mathrm{singleWeight}(d,e)\sqrt{\sigma x^2+\beta' x},
\quad A=6bP(0.60+0.5(H+3.402),0.5)e^{H-a/2},\quad
\beta'=0.12e^{b-2Y-H}.
```

The actual complete modulus `15ℓ` has logarithm bounded by `H+3.402`, and the finite T5 input is valid at every primitive conductor of that modulus. The two Hilbert–Schmidt sum estimates, taken after expanding the squared entry bound, give

```math
\delta=A\sqrt{\sigma\,0.17^2+\beta' C_{HS}(U)},\qquad
C_{HS}(U)=\frac4{15}\{0.36^2(\log U+2.3)+8.01\cdot1.14^2\}.
```

The normalizer has an independently proved lower bound, in the form

```math
\frac{\alpha}{V(N,z)G}\leq \frac{1.322}{0.738}\frac{Z}{\log U+2.03}.
```

Then the F₃ price is bounded by

```math
10^{-8}+\frac{1.322}{0.738}\frac{Z}{\log U+2.03}
\frac{M+\delta}{(1-3/(z-1))^2}.\tag{4}
```

Here `10⁻⁸` is the independently charged endpoint. The directed expression uses a lower bound `H/2−10⁻⁷` on `log U`, an upper exponential and upper square root for the radicand, and a positive lower bound for the denominator. Its exact rational formula is checked against the fee for each of the 1283 refined finite subcells. The key and source-geometry checks use endpoints and cutoffs in units of 1/256.

- `Second/Frames/CompactFWindow.lean:19,51`, `finite_T5_refined`, `finite_actual_T5`; `CompactFActual.lean:22,45,63`, `compactF_units`, `compactF_allT5`, `compactF_actual_mass`.
- `Second/Frames/CompactGram.lean:16,19,26,52`, `compactError`, `compactHS`, `compactError_sum`, `compact_entry`; `CompactHarmonicNorm.lean:95`, `compactHS_first`; `CompactSquareNorm.lean:66`, `compactHS_square`; `CompactInner.lean:81,133`, `innerMassPow_compact_one`, `innerMassPow_compact_two`. These establish the true weighted two-column sums before applying the abstract Hilbert–Schmidt estimate.
- `Second/Frames/CompactPhysical.lean:17,45`, `compact_gram_uniform`, `compact_reflected_mass`; `CompactNormalize.lean:103`, `compact_trace_ratio`; `CompactPrincipal256.lean:359`, `principal`; `CompactEndpoint.lean:43,88`, `compactU_log_floor`, `compact_endpoint`.
- `Second/Frames/CompactNumericRead.lean:47,69`, `formula_cast`, `compact_formula_price`; `CompactNumericCertificate.lean:21,24,30,40`, `numericRows_checked`, `numericRows_keys`, `numericRows_cover`, `numericRows_subcell`; `CompactFRowRead.lean:19`, `CompactPrincipal.NumericRow.reflected_F3`. This last result is an upper bound on the F₃ of the actual cell, including the endpoint and the principal term, to the common ordinary-row price interface. The finite high G₃ is handled by the independently proved actual row integer estimate, not by extrapolating (4).

### 4.5. The full half-line L≥4600

Fix `Z=0.089L`, `Y=L/3`, and `U=floor(exp(0.2425L))`. The F₃ has a short and two equal high prime windows. The G₃ has unequal medium and high prime windows with `M_cut=L/6`, and the normalized density scales 1/4 and 1/6 respectively. The complete base is 15, and primitive character estimates are proved for both long factors at every divisor of the actual union modulus. The common entry estimate is

```math
A_{de}=6L^3 e^{-0.015L}\,\mathrm{singleWeight}(d,e)\sqrt{6\,\mathrm{level}(d\cup e)/U^2}.
```

`halfError_trace` proves that its summed square is no larger than `10⁻²⁸` uniformly on the full half-line, so the Gram norm is at most `M+10⁻¹⁴`. No fixed terminal value of N is used. The principal masses are bounded by `M_F=0.2814`, `M_G=0.245`. The normalized trace comparison is

```math
\frac{\alpha}{V(N,z)G}\leq 1.80\cdot\frac{0.089}{0.242}.
```

With `z≥12000`, the actual large-reflected masses in units of B* are bounded by `0.187` for the F-frame and `0.163` for the G-frame. The small reflected endpoint is at most `0.001`. The final row prices used are `F₃≤0.190` and `G₃≤0.25`. These deliberately allow slack. The formulas establish real row bounds for every integer in the range, rather than a limit on the density of representations.

- `Second/Frames/HalfRectangles.lean:20,22,106,120,158,176`, `halfBase`, `halfU`, `middle_T5`, `high_T5`, `halfG_T5all`, `halfF_T5all`; `HalfInputs.lean:75,101,120,145`, `frame_short_mass`, `frame_spacing`, `frame_units`, `frame_T5`. The exact long-window geometry is part of these source estimates.
- `Second/Frames/HalfMass.lean:20,112`, `halfF_mass`, `halfG_mass`. The F source is the independent principal integral `SignedReflection.Reciprocal.Main.infinite_main`, while the G source directly bounds the three distinct factor-window masses via reciprocal-prime integrals.
- `Second/Frames/HalfMatrix.lean:27,47,71`, `half_log_modulus`, `half_price`, `half_error_entry`; `HalfHS.lean:15,36,62,91`, `halfError`, `half_decay`, `halfError_trace`, `frame_gram_uniform`; `HalfTrace.lean:109`, `half_trace_ratio`.
- `Second/Frames/HalfFinal.lean:23,74,119,129,140`, `half_large_price`, `half_endpoint`, `halfF_L_eq`, `halfF_row_bound`, `halfG_row_bound`. The last two permit the final ordinary half-line argument to use the actual distinct-factor row quantities under the same base normalization.

## 5. Arithmetic inputs and the quadratic form

The reflection estimates use the actual product geometry, Euler factors, the primitive-character bound T5 from the explicit formula, spacing of the short prime variable, the Mellin integral T8 and bounds on the principal ordered mass. The reciprocal-prime calculations control that principal mass and the short-variable distribution. The restriction to reflected primes enters the correlation vector in (1). The upper bound follows from the Gram matrix estimates for the full columns. On the infinite interval these give `Second.Frames.halfF_row_bound` and `Second.Frames.halfG_row_bound`. The names at the end of this section are the declarations used by the representation theorem.

On the unit locus a local column is proportional to $1-(p-1)\mathbf1_{p\mid N-n}$. Squarefree labels are closed under taking subsets, so the columns and the corresponding truncated divisor indicators are related by an invertible triangular change of basis. Nonunit terms introduce a second divisibility condition. Their loss is included in the column estimates.

To recover the scalar comparison in this basis set $Q(i)=\sum_d h_d u_d(i)$. The inequality $Q(i)\ge G(1-\epsilon)$ on selected prime rows gives

```math
yG^2(1-\epsilon)^2\le\sum_i w_i Q(i)^2.
```

At the fixed vector $h$, the diagonal Gram estimate yields $y\le(M+\bar B)/(G(1-\epsilon)^2)$. The uniform estimate gives (3). The diagonal comparison (2) is weaker than this fixed-vector inequality when its denominator is positive, by the identity

```math
(1-\epsilon)^2-[1-2\epsilon(1+\bar B/M)]
     =\epsilon^2+2\epsilon\bar B/M\ge0 .
```

The bounds agree for zero loss. More generally, for known relative losses $\theta_d$ in the individual correlations, the reciprocal diagonal in (1) has the variational formula

```math
\left(\sum_d \frac{h_d^2(1-\theta_d)^2}{D_d}\right)^{-1}
 =\inf_{v:\,\sum_d h_d(1-\theta_d)v_d\ne0}
  \frac{\sum_d D_d v_d^2}{(\sum_d h_d(1-\theta_d)v_d)^2}.
```

Weighted Cauchy gives the lower bound and $v_d=h_d(1-\theta_d)/D_d$ attains it when the correlation vector is nonzero. Thus the same last inequality admits a quadratic majorant interpretation. Its numerical content comes from the character and Mellin estimates that bound the entries of $\Gamma$ on the actual sample.

### Declaration-level cross-check of the reused arithmetic inputs

The following references give the exact calls from the reflected estimates into the shared library. They are checked on the proof graph of `Second.all_even_chen`.

| Reused declaration or new leaf calculation | Actual mathematical role |
|---|---|
| `SpectralChen.Intervals.Rows.Ordered.Micro.T5'`, `.Micro.T9` in `GlobalOrderedMicroBand.lean:17,27` | Each theorem is stated for the actual cell and gives a primitive long-transform bound or short mass and spacing. The T5 proof uses `micro_T5` and a checked analytic window price. T9 uses `Shell.bounds` at the matched geometric cutoffs. The separate old `.Micro.F1` theorem is not an input to either one. |
| `SpectralChen.Intervals.Rows.Ordered.Shell.T5`, `.Shell.T9` in `GlobalOrderedLowerPacket.lean:30,44` | Actual analytic primitive and short-window moment prices. The checked quote depends on long-window geometry. The old packet fee values are not assumed as an arithmetic bound for a surviving set. `.Shell.F1` is a subsequent theorem in that file and is absent from the new middle input. |
| `SpectralChen.Intervals.Rows.Ordered.Cell.T5_S06`, `.T5_S07`, `.T5_S08`, `spacing_S06`, `spacing_S08` | Independent character estimates and short-prime spacing for the actual middle cell windows. The certified entry edges give direct body dependencies of `Second.Frames.middle_second_input` and `Second.Frames.middle_high_input`. |
| `SpectralChen.Intervals.Rows.Ordered.Shift.finite_window`, `SpectralChen.Intervals.Rows.Ordered.Cell.weighted_finite_error` | Shifted smoothed explicit formula and prime-power conversion. The certified entry edges identify the direct consumer as `Second.Frames.finite_T5_refined`. |
| `SpectralChen.Intervals.Rows.Ordered.Cell.infinite_T5`, `weighted_error`, `weighted_finite`, `spacing_bound` | The half-line long-transform/short-moment inputs. The direct consumers in the certificate are `Second.Frames.halfF_T5all`, `Second.Frames.weighted_difference_wide`, and `Second.Frames.frame_spacing`. The new `WidePrime.tail_T5_wide` covers the shifted unequal long windows used in G₃. |
| `SpectralChen.Intervals.Fourier.second_moment`, `mellin_norm` and `SpectralChen.Intervals.Rows.Ordered.Moment.T8`, `SpectralChen.Intervals.Rows.Ordered.Cell.kernel_energy` | Exact unit-character orthogonality with the short-prime collision bound, followed by an absolute Mellin integral. The new `Second.Frames.weighted_height_source`, `grouped_energy`, `grouped_T8_T9`, and `Second.Frames.AsymFrame.T8_T9_all` combine these estimates. Here a complete character group at a potentially large modulus is averaged, and the square-root moment arises without assuming a surviving-prime count in that modulus. |
| `SignedReflection.Reciprocal.Micro.high_cost`, `SignedReflection.Reciprocal.S45.row_bound`, `SignedReflection.Reciprocal.S08.valid_bound`, `SignedReflection.Reciprocal.Main.infinite_main` | Each relevant non-Boolean conclusion is a bound for `Cell.L N (fun _ => 1)` on an actual ordered product cell. The middle two also return `Σ_{q∈short}1/q`. Hence they bound the unselected total mass and its short-variable moment. The first is independently proved by `ReciprocalHighCore.high_row`, packed convolution and window quadrature. The others use the certified principal quadrature or, on the half-line, the actual sum over q and the independent polynomial Mangoldt estimate for the two long coordinates. |
| `SpectralChen.Intervals.Rows.Ordered.Cell.weak_survival` and the Euler lower-bound declarations used through `middleV_read`, `Grid.v_lower`, `Grid.v_le_V` | The first proves `1≤z V(N,z)` by diagonal factors and telescoping, and is used for the half-line endpoint only. The latter apply to the Euler product V itself. Their conclusions are multiplicative product inequalities, without a lower count of surviving first-prime rows. |
| `Second.Frames.HS_trace`, `compactHS_square`, `compactHS_first`, `compactError_sum`, `halfError_trace`, `hilbertSchmidt_gram` | The squares of the entry majorants are summed over squarefree column labels, splitting into intersection and two remainders. The subsequent estimates involve reciprocal integer sums, squarefree weights, elementary Euler products and the finite prime factors of N. They apply to the matrix of the physical sample and require no previously proved upper bound for a filtered prime sample. |
| `Second.Frames.column_convolution`, `column_trace_lower`, `column_trace_compact`, `coprimeH_drop_prime`, `coprimeH_lower`, `coprimeH_extend` | The lower bound concerns column trace G, the sum of positive squarefree label weights. `coprimeH_drop_prime` uses the injection `n↦n/p` to control a weighted harmonic sum of **integers** coprime to a fixed prime set, and its iterated form proves the density factor times `log(U+1)`. The improved compact trace adds an elementary mod-30 harmonic formula and Euler convolution. Thus there is genuine arithmetic combinatorics in the auxiliary label space. It is not a use of an old lower bound for sieve survivors in the prime or reflected-product sample. A requirement that excludes even weighted coprime-integer label counts would need a stronger formulation of the permitted method. |

#### Reproduction from the single-root declaration certificate

The root of the certificate is `Second.all_even_chen`. In `reuse.tsv` there are 7,924 shared declarations, of which 7,915 are reachable in the body graph. `modules.tsv` lists 279 shared modules and the number of their reachable declarations. These lists and `entry-edges.tsv` can be joined by declaration ID with the complete `main-root.tsv` kernel/body graph (or its gzip distribution). The IDs below refer to these tables; the same comparison can also be performed using fully qualified names. Every cited edge is in the body graph.

| Caller ID and declaration | Shared dependency ID and declaration |
|---|---|
| 26562 `Second.Frames.short_source_reflected` | 32591 `SpectralChen.Intervals.Rows.Ordered.Micro.T5'`; 80927 `SpectralChen.Intervals.Rows.Ordered.Micro.T9`; 62204 `SignedReflection.Reciprocal.Micro.high_cost` |
| 106860 `Second.Frames.middle_low_input` | 90591 `SpectralChen.Intervals.Rows.Ordered.Shell.T5`; 146871 `SpectralChen.Intervals.Rows.Ordered.Shell.T9` |
| 9580 `Second.Frames.middle_second_input` | 68119 `SpectralChen.Intervals.Rows.Ordered.Cell.T5_S06`; 92215 `SpectralChen.Intervals.Rows.Ordered.Cell.T5_S07`; 54956 `SpectralChen.Intervals.Rows.Ordered.Cell.spacing_S06` |
| 61784 `Second.Frames.middle_high_input` | 142960 `SpectralChen.Intervals.Rows.Ordered.Cell.T5_S08`; 104201 `SpectralChen.Intervals.Rows.Ordered.Cell.spacing_S08` |
| 120390 `Second.Frames.MiddleSourceRow.principal_and_short` | 94088 `SignedReflection.Reciprocal.S45.row_bound`; 102715 `SignedReflection.Reciprocal.S08.valid_bound` |
| 123679 `Second.Frames.finite_T5_refined` | 66104 `SpectralChen.Intervals.Rows.Ordered.Shift.finite_window`; 121617 `SpectralChen.Intervals.Rows.Ordered.Cell.weighted_finite_error` |
| 106448 `Second.Frames.AsymFrame.T8_T9_all`, 116779 `Second.Frames.grouped_energy` | 92026 `SpectralChen.Intervals.Rows.Ordered.Cell.kernel_energy`; 94511 `SpectralChen.Intervals.Rows.Ordered.Moment.T8` |
| 150481 `Second.Frames.halfF_T5all` | 124059 `SpectralChen.Intervals.Rows.Ordered.Cell.infinite_T5` |
| 19738 `Second.Frames.weighted_difference_wide` | 96914 `SpectralChen.Intervals.Rows.Ordered.Cell.weighted_error`; 110336 `SpectralChen.Intervals.Rows.Ordered.Cell.weighted_finite` |
| 142646 `Second.Frames.frame_spacing` | 113112 `SpectralChen.Intervals.Rows.Ordered.Cell.spacing_bound` |
| 50661 `Second.Frames.halfF_mass` | 113244 `SignedReflection.Reciprocal.Main.infinite_main` |
| 819 `Second.Frames.half_endpoint` | 82325 `SpectralChen.Intervals.Rows.Ordered.Cell.weak_survival` |

An exact basename-component search in the `name` column of `reuse.tsv`, over both its kernel and body entries, finds no old `F1`, `F1_modulus`, `F1_finite`, `F1_spectrum`, `finite_F1`, `lower_F1`, `middle_F1`, `lower_packet`, `middle_packet`, `table_F1`, `packet_bound`, `avoid_target`, `avoid_projection`, `T1`, `triple_bound`, `reflect_inputs`, `product_estimates`, `product_seed`, `prime_seed`, `finite_product_cap`, `reflected_survival`, `reflected_bound`, `prime_reading`, `nonnegative_test`, `prime_mask`, or `finite_prime_cap`. Searching the component `prefixMask` returns exactly one declaration, `SpectralChen.Resolvent.prefixMask.match_1`, body ID 10106, whose caller ID is 98934. The actual definition `SpectralChen.Resolvent.prefixMask` is absent. The older optional `Second.Frames.ordered_diagonal_bound` is absent as well; the row used by the root is covered directly by `Second.Rows.Reflection.F₃_frame` and `G₃_frame`.

#### Why the generated matcher appears

The old module `SpectralChen/Transfer/GlobalResolventSample.lean:29–40` defines, among other objects, the scalar product normalizer

```lean
def g (p : ℕ) : ℝ := 1 / (p - 1 : ℝ)
def v : List ℕ → ℝ
  | [] => 1
  | p::I => (1-g p)*v I
```

The Lean elaborator shares the generated list-case function between the two recursive list definitions in this file. The declaration printed by `#print SpectralChen.Resolvent.prefixMask.match_1` is

```lean
@[instance_reducible] def SpectralChen.Resolvent.prefixMask.match_1.{u_1} :
    (motive : List ℕ → Sort u_1) → (x : List ℕ) →
    (Unit → motive []) → ((p : ℕ) → (I : List ℕ) → motive (p :: I)) → motive x :=
  fun motive x h_1 h_2 => List.casesOn x (h_1 ()) fun head tail => h_2 head tail
```

It contains only the list eliminator, with arbitrary motive and branch handlers. It has no residue test, numerical condition, recursion on a prime sample, or arithmetic estimate. The kernel definition of `v` is `fun x => List.brecOn x SpectralChen.Resolvent.v._f`. The printed auxiliary `v._f` matches the input list; its empty branch returns 1, and its `p::I` branch returns `(1−g p)` times the previously computed value on I. The underlying mathematical expression is exactly `v(P)=∏_{p∈P}(1−1/(p−1))`.

This can be verified entirely in the single-root graph. One actual path in `main-root.tsv` is

```
15319  Second.Frames.compactF_actual_mass
  → 29768  SpectralChen.Resolvent.v
  → 98934  SpectralChen.Resolvent.v._f
  → 10106  SpectralChen.Resolvent.prefixMask.match_1
```

The last node has only these seven dependencies in both its `kernel` and `body` fields: 4792 `Unit.unit`, 71651 `List.cons`, 79605 `List`, 81759 `Unit`, 95093 `Nat`, 98809 `List.casesOn`, and 150714 `List.nil`. A second direct consumer of `v` is 148478 `Second.Frames.density_lower`. Both use `v` for the reference Euler product, independently of the old prefix test. All seven reused declarations of `GlobalResolventSample`, as recorded in `modules.tsv` and `reuse.tsv`, are 56748 `g`, 96380 `g_pos`, 10106 the generic matcher, 50741 `seven`, 29768 `v`, 98934 `v._f`, and 124358 `v.eq_2`. In particular the old sample's mask, transition, lattice bound and root-reading theorem do not enter through this module.

The shared modules `GlobalResolvent`, `GlobalResolventCheck`, `GlobalResolventData`, `GlobalResolventPoints`, `GlobalResolventPrices` and `GlobalResolventStates` represent a separate abstract integral majorant and its certified scalar quadrature. Their actual consumers include `Second.Flow.DirectSteps.at_grid`, `Second.Flow.infinite_pair_reading` and `Second.Flow.infinite_mark_sum`. In the reflected Gram argument `GlobalResolventExpTable` supplies the directed elementary exponential bounds, and `GlobalResolventSample` supplies the Euler product just explained. The sole reused theorem of `GlobalResolventSquare` is `SpectralChen.Resolvent.Finite.Corrections.inverse_totient` (ID 55985), an elementary reciprocal-totient estimate. The two reused declarations of `GlobalResolventReceipt` are `SpectralChen.Lanes.val.eq_1` and `SpectralChen.Resolvent.Finite.opening`. The module census therefore gives a consistent account of the old algebra and scalar analytic inputs separately from any old prime-sample upper or lower conclusion.

The finite high branch of the root passes through `Second.Flow.Compact.compact_high_positive`; the half-line passes through `Second.Flow.infinite_cell_positive` and `Second.Flow.infinite_positive`, with explicit dependencies on `Second.Frames.halfF_row_bound` and `Second.Frames.halfG_row_bound`. This declaration-level evidence supports the stated independence from the older arithmetic filtered-sample bounds. The separate quadratic variational equivalence in Section 5 remains a mathematical limitation.
