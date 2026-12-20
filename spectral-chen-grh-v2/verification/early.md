# Early spectral range, Lean acceptance map

All theorem names in the ordinary early modules below are qualified by
`Second.Early` unless explicitly given otherwise. G is
`SignedReflection.Targets.GRH` (ordinary RH and primitive Dirichlet
GRH). The row variable N is a positive even natural number and
L = log N. No external finite verification proposition is needed.

Sections 1–6 identify declarations in the verified body-edge closure
of the single root `Second.all_even_chen`. Module ranges identify
certificate files. Section 7 identifies a separately checked one-cell
absolute-price comparison and its supporting declarations.

## 1. Cell intervals and finite endpoint

| Domain of L | Data and verified coverage | Actual consequence |
| --- | --- | --- |
| L < 14, N ≥ 4 | `SignedReflection.FiniteBits.below14`, `SignedReflection.FiniteBits.single` | `Second.binary_small_positive` uses the independent binary certificate and `SignedReflection.counts_exact` |
| 14 ≤ L < 21 | `rows02` (112 rows, endpoint left/16), `coverage02`, `checked02` | `very_short_range_of_checked` |
| 21 ≤ L < 11650/400 = 29.125 | first 89 rows of `groups03`, `coverage03`, `checked03`, `low03_reflected_fee` | `micro_range_of_checked` through `micro_row_of_checked` |
| 29.125 ≤ L < 5411/128 | remaining 106 rows of `groups03`, `ShortBesselRows.checked`, `late03_reflected_fee` | same `micro_range_of_checked` |
| 5411/128 ≤ L < 56 | 146 rows of `groups45`, `coverage45`, `checked45` | `forty_range_of_checked` via `forty_row_of_checked` |

S03 actually ends at 16950/400 = 42.375. S45 starts at 5411/128 =
42.2734375, so the overlap is explicit. The reflection split inside
S03 is at the exact row boundary 11650/400. The unified theorem
`Second.short_spectral_of_prices` dispatches on L = 21 and L =
5411/128, and on the row lower endpoint for the S03 reflection choice.
At L = 56 `Second.combine_ranges` passes to the next analytic range.

## 2. Ordinary and power-marked actual spectral source

Let Q be the marked prime power or 1 and d the product of the active
primitive coordinate moduli. The source height condition is
log Q + x ≤ L/2 with cost(A) ≤ x. It implies Qd ≤ sqrt N by
`root_level`. In the early boxes, with η=50/193, the spectral error
on the real star sample is bounded by the character source with error
constant c and external totient ratio β ≥ φ(Q)/Q. Its finite
normalization is Q and the real active survival, encoded by
`actual_early_box` as

    Feasible (r Z) H eta c 10000000 x β (actual N Z Q).

The exact conditions include log Q ≤ H/2−x, activeSurvival N Z ≥
1/1000, positive N and Q, Z < log p for each p dividing Q, and the
Band hypothesis for each support A. `actual_early_box` verifies the
box density bound from `Second.Rows.ActualDensity.actual_cap`, all
actual support coefficients via `band_height`, and sample support via
`Second.Rows.ActualDensity.normWeight_support`.

| Range | Source c for Q=1 / Q>1 | Actual hypotheses and theorem |
| --- | --- | --- |
| 14 ≤ L ≤ 21 | .558 / −.205 | `very_short_box`, exp Z < 11, N ≥ 16, suitable Q at least 11 with φ(Q) ≥ 10 and coprime to N and tiny exceptional bases |
| 21 ≤ L ≤ 43 | .542 / −.207 | `micro_box`, exp Z ≤ 240, suitable Q at least 13 with φ(Q) ≥ 12 and coprime to N and small exceptional bases |
| 42 ≤ L ≤ 56 | .601 / −.061 | `forty_box`, Z ≤ L/10 and at most two distinct primes dividing Q, suitable Q at least 59 with φ(Q) ≥ 58 and relevant coprimality |

The marked hypotheses are established for actual q and q² by
`primePower_conditions`, `mark02_conditions`,
`mark03_conditions` and `mark45_conditions`. S02 retains the actual
factor φ(Q)/Q in the marked source and affine support. S03 and S45
use β=1 in their concrete marked readers, with the exact final
division by φ(Q). The source bodies include `plain_cost_band`,
`early_marked`, `micro_marked`,
`Second.Rows.ActualDensity.high_uniform_band` and `high_short_marked`.
They invoke the primitive and quadratic spectral input through
`SignedReflection.Targets.GRH.primitive`,
`SignedReflection.Targets.GRH.quadratic` and
`SignedReflection.Targets.induced_star`.

The positive-channel singleton recurrence uses u=.9978. For a
coordinate prime p the transfer multipliers are
a = 1/(u(p−2)) and βp = (1+u(p−2))/p. Both are rounded upward at
S=2^52. Its two affine coefficient updates are implemented by
`Second.Flow.AffineNat.move`. Choosing one of the two entire
coefficient pairs is justified by the same support condition
(`Second.Flow.AffineNat.choose_valid`). The actual supported
source and singleton recurrence are checked before reading the upper
and lower terminal prices.

* S02: `source02`, `safe02Piece`, `Safe02Rules.sound`,
  `actual02_support`, `safe02_relative`, `relative_choose` and
  `relative_move`. The actual body path from `actual02_support` goes
  through `safe02_relative` and `relative_move` to
  `Second.Flow.support_singleton`. A source is available when d·Q·prefix≤R, and
  the exact singleton move when d·Q·p≤R. `safe02Price` reads the
  total of the retained affine pair at n=3. `low02_set` proves the
  full three-coordinate prime set {3,5,7}. `very_short_plain_lower`
  reads FF ≥ 1−16/10^12−D on the actual star sample.
  `very_short_mark_upper` reads a true q^a progression as
  (1+price+eh(16384)(3L/2)/v)/φ(q^a).

* S03 and S45: `Config.sourcePack`, `Config.packedReplay`,
  `packed_actual_valid`, `packed_F_price`, `packed_V_price`.
  `packedProfile_of_certificate`, `PackedVerified`,
  `packed_replay_valid`, `packed_advance_valid`,
  `fast64_table`, `fast32_table`,
  `config03_literal_valid`, `config45_literal_valid` establish
  the literal clock and same directed lane recurrence. The packed
  implementation directs the second update upward through two divisions,
  x1 + ceil(m1(x1+ceil(b1 y1/S))/S). `Pack.roundedMove_major`,
  `Pack.roundedMove_eval`, `Pack.choose_read` and
  `PackedGrid.advance_valid` establish the safe replacement and the
  two coefficients use the same valid chosen pair.
  `micro_star_mark_price` and `micro_star_plain_price` read the
  actual spectral star progressions with exactly the same h=16384
  and marked-power φ normalization. The corresponding S45 readers
  are `forty_star_mark_price` and `forty_star_plain_price`.

## 3. Numerical prices at the actual ordinary rows

### S02

Let B=10^10, R be the row's directed root cut, P the complete price
`safe02Price`, lq its verified upper log q entry, and b16=left+1 (the right endpoint is b16/16).
With S=2^52, the checked individual ordinary q fee is ceil(B(S+P(q))/[S(q−1)]).
The q² mass fee is ceil(B·b16/[20q(q−1)]). If q²≤R the smaller valid
power-marked fee ceil(B(S+P(q²))/[Sq(q−1)]) is selected. The q² fee whose base q is beyond the direct Y interval is charged twice. The complete prime list
up to 1500 and log readings are proved by `primes02_match`,
`primes02_complete`, `primes02_log`. Individual prices and their
actual star reading are `oneFee02`, `squareMassFee02`,
`squareFee02`, `very_short_ordinary_point`, `square02_point`,
`actual_ordinary02`, `actual_square02`.

Set D = ceil(BP(1)/S), Rst = ceil(3(3·baseCount+55)b16·B/(10R²)),
T = the checked terminal price, A = ordinaryBook02,
Qb = squareBook02 and F = row.reflection. The exact inequality is

    10000(2(D+Rst+T+F+100)+A+Qb)+23·2B < 10000·2B.

It is the proposition inside `checkActualRow02`, equal to the
list implementation `checkListRow02` by `checkListRow02_eq`.
The four-row kernel comparison modules Cert02.G0 through Cert02.G27
prove `checked02` via bodies such as `Cert02.G0.checked` and
`Cert02.G27.checked`. `actual_numeric02` reads the
strict real inequality with allowance .00230, and
`very_short_cell_positive` applies the actual reflected row price,
short-mode budgets and restoration.

### S03

Set k = row.lo·2/25 on the 64-bin clock and i=4row.Z, j=4row.Y,
J=min(j,832), S=2^52. Let X be the upward packed envelope, d the
downward price, W(l)=1+X(k−l)/S, and U=squareCap03/S.
The real ordinary and square prices are

    A = Σ_{i<l≤j} bins03[l].1/S · W(l)
        + 1_{j>832}·2 err03(j) W(j)/S,
    Qb = Σ_{i<l≤J} bins03[l].2/S · Wsq(l),
    Wsq(l) = min(U,W(2l)) if 2l≤k, otherwise U.

The directed terminal/restoration multiplier is

    B = 36·ceil(S prec/lower(row.lo,800))/S
        + 1.1·ceil(S prec/lower(min(416,2row.Y),32))/S.

The inequality

    d(k)/S + (A+Qb)/2 + U·B + row.reflection/10^10 < 1−.00230

is the real reading of `checkActualRow03` by `actual_numeric03`,
with `ordinaryNat03_eq` and `squareNat03_eq`. The exact packed
weighted sums are also read by `dotOrdinary03_eq`,
`dotSquare03_eq`, and `checkedDot03_of`. Core and tail reciprocal
bin validity are proved by `micro_core_checked` and
`micro_tail_checked`, not floated numerical estimates. The 51 grouped certificate modules Cert03.G0 through Cert03.G50
prove `checked03` via bodies such as `Cert03.G0.checked_rows` and
`Cert03.G50.checked_rows`. `micro_cell_positive` supplies the actual strict
count conclusion after the appropriate F₃ reflection estimate.

### S45

Set k=row.lo/8 on the 32-bin clock, X the marked envelope and d the
downward price, J=min(416,row.lo/16). Write

    A = units(Short.markedCost lastPrime X k (row.Y/4))/2,
    Qb = units(Short.squaredCost lastPrime X k J),
    T = 15 row.hi·row.tail/(100·128·row.v).

The exact checker verifies

    d(k)/S+A+Qb+T+row.reflection/10^12+.0025+.00004 < 1−.00230.

Its arithmetic is `checkActualRow45` and real reading
`actual_numeric45`. The verified coverage and actual schedule
are `forty_actual_set`, `forty_counts`, `forty_tick_gate`,
`forty_schedule_check`, `forty_packed_valid`,
`checked45`. The reflected estimate has the additional
inactiveMark(N,Z,Y)/2, where inactiveMark is the sum of 1/(q−1) over actual
primes dividing N with Z<log q≤Y. This exact shared credit is deducted from
the actual ordinary mark budget by `actual_ordinary45_credited`
and `actual_diagonal45_credited`. The genuine physical comparison
`forty_cell_positive_credited` therefore uses the numerical
inequality above without an uncompensated inactive-prime charge.

## 4. Actual early spectral projection and reflection price

For the first 201 cells, let u=qrs be a genuine ordered prime
product in the specified short/long frame. The real columns
`lowColumn N j u` are the real parts of
105⁻¹ times the additive character at j u times the Fourier
coefficient `mod105Coeffs N j`. Put T(u)=Σ_j column_j(u) and
let ρ(u) be the true nonnegative row density. Then

    F₃·B* ≤ 7b + Σ_{j,k} Σ_u ρ(u) column_j(u) column_k(u).

The exact spectral synthesis is `lowResponse_fourier` and
`mod105Synthesis_eq`. `lowResponse_true` verifies synthesis
value one at every genuine reflected prime >7.
`lowGram_energy`, `low_true_mass_le_gram` and
`frame_F3_gram105` prove the inequality, including the exceptional
≤7 endpoint. The Gram is an actual full ordered frame over true
prime triples. `lowGram_integral` equates its energy to the
ordered weighted integral.

The integral's complete true clipped long-prime vector has phase
t=turn(N,qr) (multiplication by the inverse of qr modulo 105).
For each p in {3,5,7} and unit x:

    P_p(t) = p−2 if t is a unit, else p−1,
    C_p(t,x) = −Σ_{χ≠1} χ(t⁻¹)χ(x) if t is a unit, else 0,
    P_p(t)+C_p(t,x) = (p−1)·1_{x≠t},
    R_t(x) = Re ∏_{p∈{3,5,7}}(P_p(t)+C_p(t,x))/48.

These are `lowPrincipal`, `lowCross`, `lowLocalSpectrum`,
`tensorResponse105` and `unitResponse105` (zero on nonunits).
`tensorCancellation105` proves that for a matching unit class the
sum of the seven nonprincipal tensor contributions is exactly the
negative principal contribution and is strictly negative.
`atom_spectral_bound` retains R_t(x) on each actual long prime
before the complete vector is summed. The original phase alignment is established by the private body
`_private.Second.Early.LowSpectralIntegral.0.Second.Early.turn_pass_exact`
and its phase_read and exactPhase_aux dependencies. The full clipped vector is grouped
only by logarithmic bin and residue. There is no pass prefilter.

For a verified reciprocal bin vector B_i(x), the signed contraction
Σ_x B_i(x)R_t(x) is `lowBinSpectralMass`, bounded by stored digits
through `lowBinSpectralMass_le` and `lowSpectral_mass_bound`.
The latter groups all coordinates by residue and reads the underlying
verified reciprocal digits using
`SignedReflection.Reciprocal.Micro.box_band` and
`SignedReflection.Reciprocal.Micro.masked_eq`.
The packet curve is verified by
`SignedReflection.Reciprocal.Micro.Curve.spec` and
`SignedReflection.Reciprocal.Micro.Curve.denom`
from the actual directed packed convolution. The GRH-dependent tail
uses the independent reciprocal spectral discrepancy
`SignedReflection.Reciprocal.Micro.weighted`, with
`SignedReflection.Reciprocal.Micro.discrepancy` and
`SignedReflection.Reciprocal.Micro.tail_mass` in the body closure.
The exact integral
estimate is `low_inner`, `low_double_inner`, `low_integral`.
The physical normalized price is `packet_low_reflected` and
`row_low_reflected`. Their hypotheses include verified packet,
actual cutoff, exact Y and b, positive N and
B*=N·V(N,exp Z)/6. `low02_reflected_fee` and
`low03_reflected_fee` verify all actual row keys and normalization.

The main body path to the sign cancellation starts at
`Second.all_even_chen`, then `Second.all_even_positive`,
`Second.short_spectral_of_prices`, `low02_reflected_fee`,
`row_low_reflected`, `packet_low_reflected`, `low_integral`,
`low_double_inner`, `low_inner`, `lowSpectral_mass_bound`,
`lowBinSpectralMass_le` and `tensorCancellation105`. The corresponding
orthogonality branch from `low_inner` passes through
`atom_spectral_bound`, `unitResponse105_bounds` and
`tensorResponse105_read` to `lowLocalSpectrum`.

The local projector is algebraically identical to the exact
3,5,7 congruence projector. The signed spectral calculation proves
its integral price on the full measured prime vector. It does
not assert a distinct numeric saving over exact evaluation of the
same projector.

## 5. The later 106 S03 reflected cells

Use a complete base unit-group frame at {3,5,7,11}, with permitted
short singleton prime columns between 11 and U, U≤W=floor(exp Z)<221.
The actual no-loss physical incidence and full-block Bessel estimate
are `Second.Frames.short_no_lost`,
`Second.Frames.full_joint_bound` and
`Second.Frames.short_actual_reflection`. The true active conductor
support and frequency multiplicities are proved by
`Second.Frames.activeConductor_support`,
`Second.Frames.activeSupport_card`,
`Second.Frames.short_support_image`,
`Second.Frames.short_conductors_count`. The actual analytic source
is `Second.Frames.short_source_reflected`, which reads true-window
`SpectralChen.Intervals.Rows.Ordered.Micro.T5'`,
`SpectralChen.Intervals.Rows.Ordered.Micro.T9` and principal mass
`SignedReflection.Reciprocal.Micro.high_cost` against the new
physical normalization.

The eight nonzero base blocks and their weights are `shortBlocks`.
The row fields a,b are divided by 400, Z,Y by 16,
M=m/2^52, σ,β,J,B by 10^9, and R₂,R₄ by 10^12.
For d=1, p or pq, set X=J log d, with directed upper log and square
root. Let R₂ and R₄ denote the upper square roots of the averaged
second and fourth conductor moments of B+J log f. For block k,

    costTerm(d,k) =
      w_k sqrt(σ+β exp(b−2Y)/(d k)) ·
      [.259(R₄+2R₂X+X²)+1.296J(R₂+X)+1.884J²].

The nonnegative variance (R₂²≤R₄), every moment and outward root
are checked in `ShortBesselRow.moments`, read by
`ShortBesselRow.moment2_read`, `ShortBesselRow.moment4_read`,
`Second.Frames.short_middleP_read` (using the verified variance inequality),
`Second.Frames.short_blockMoment_read` and
`Second.Frames.short_cost_read`. For r_p=(p−1)/(p−2),

    energy = cost(1)+3 Σ_{11<p≤U} r_p cost(p)
                     +2 Σ_{11<q<p≤U} r_q r_p cost(pq),
    G = 1+Σ_{11<p≤U} 1/(p−2),
    base = ∏_{11<p≤W} r_p,
    fee = (base/G)·(M+(3b/2)energy exp(−a/2))+10⁻⁷.

The exact edge certificate is
6bW exp(−a)·base/( (1/2)(3/4)(5/6)(9/10) )≤10⁻⁷.
Each row's conductor, geometric, moment, endpoint and price
comparisons are `ShortBesselRow.good`, including the fee comparison
at 10^12 and its exact conversion to the ordinary row scale 10^10.
All 106 rows are proved by the ShortBesselCert.G0 through G13 modules
and aggregated in `ShortBesselRows.checked`, via body names such as
`ShortBesselRows.G0.checked` and `ShortBesselRows.G13.checked`. `ShortBesselRows.for_actual_row` and `ShortBesselRows.for_source` match both
the actual independent window source (M, σ, β, J, B) and the same
ordinary S03 row. `Second.Frames.short_reflected_read` provides the
actual F₃ bound and `late03_reflected_fee` connects it to the new
ordinary row. The main body reaches `Second.Frames.full_joint_bound`
through `late03_reflected_fee`, `Second.Frames.short_reflected_read`,
`Second.Frames.short_source_reflected` and
`Second.Frames.short_actual_reflection`. The numeric and analytic
branches meet at `Second.Frames.short_reflected_read`, which uses the
checked row supplied by the caller and reads its directed energy via
`Second.Frames.shortEnergy_read`.

## 6. S45 reflected row and exact credit

The actual middle reflected row is
`Second.Frames.middle_reflected_actual`, supplied by
`Second.Frames.middle_low_input` from the true spectral window
sources, `Second.Frames.grouped_T8_T9` and the true weighted joint
Gram. The complete base character blocks use
`Second.Frames.local_mask_expansion`,
`Second.Frames.joint_nonprincipal_weighted`,
`Second.Frames.toCharacter_conductor_dvd`, and
`Second.Frames.base_fourth_mean`. Directed scalar normalization
uses `Second.Frames.middle_principal_mass`,
`Second.Frames.middle_price_upper` and the finite exact row lookup
`Second.Frames.forty_exact_lookup`. The actual bridge
`Second.Frames.forty_reflected_fee` concludes

    F₃ ≤ row.reflection/10¹² + .0025 + inactiveMark(N,Z,Y)/2.

The extra .0025 is present in the same verified S45 ordinary
inequality. The inactive-prime term is treated by the exact
credit in section 3, which accounts for that coefficient exactly once.

## 7. One-cell signed price ablation

The comparison is separately checked and does not appear in the main
root body closure. Its actual S02 row is left=225, or
[14.0625,14.125]. The original signed certificate body is
`Cert02.G0.checked1` for `Cert02.G0.row1`. It reaches the main root
through `Cert02.G0.checked`, `checked02` and
`Second.short_spectral_of_prices`; its reflected estimate follows
the actual `low02_reflected_fee` chain in section 4. The comparison
replaces the sum of eight signed aggregate
block moments by the sum of their absolute values, with the same
underlying verified bin words. The fixed phase is 67.
`LowAblation.blockCoeff_read` identifies each integer term with
the corresponding complete principal/nonprincipal character
product (a separately proved spectral reading).
`LowAblation.blockMoment`, `LowAblation.absoluteNumerator`,
`LowAblation.absoluteBin` encode its exact digit-weighted aggregate value,
with upward division by 48. In the fixed phase score=15; the
normalized single-phase envelope uses the same window convolution
and divides by E=10^10 upward.

Using only eight q bins, 24 r bins and twenty long-prime bins,
`LowAblation.partialPay_read` gives the exact positive partial sum
8587395786622540287739821332937972558.
`LowAblation.partialPay_le` embeds this into the full unrounded
single-phase sum. The generic nonnegative convolution comparison
`LowAblation.convolution_le` establishes that the upward rounded
convolution is at least the unrounded sum divided by E. The actual endpoint
normalization with minimum N=1280165, b=5650/400 and
vbase=3125000000 gives a downward fee floor 597054772/10^10
(`LowAblation.partial_lower_price`). This is already larger than
the remaining pre-reflection budget .0548523759. The signed fee is .0524473779. The exact base cost is
18856952482 in units of 2·10^10 (`LowAblation.baseCost_read`).
With the reserve .00230, the signed surplus is .002404998 and
the partial absolute-price floor already gives surplus −.0048531013.
These exact signed integer reads are `LowAblation.signed_margin_read`
and `LowAblation.lower_margin_read` (common denominator 2·10^14).

The comparison root is
`Second.Early.LowAblation.cell_margin_sign_change_with_packet`.
Its body uses `LowAblation.packet_key` and
`LowAblation.cell_margin_sign_change`, whose two branches read
`LowAblation.signed_margin_read` and
`LowAblation.ablation_margin_of_pay` with `LowAblation.partialPay_le`.
The latter uses the exact tables `LowAblation.sEntries_read`,
`LowAblation.qEntries_read` and `LowAblation.rEntries_read`,
including individual absolute block and paired-window checks. Its
numeric comparison reads `LowAblation.partial_charged_gt`,
`LowAblation.lower_charged_gt` and `LowAblation.lowerPrice_mono`.
Thus `LowAblation.cell_margin_sign_change`
compares the same actual ordinary certified integer budget with the
signed fee and the downward fee floor of the absolute single phase.
The former has positive margin and the latter negative.
`Second.Early.LowAblation.higher_absolute_price_fails` extends the
negative margin to all larger fees. The actual packet key, phase
score, complete-block identity and generic rounded-convolution
inequality are additional verified readings. The sign comparison
uses the unrounded fee floor directly.
The comparison concerns the sufficiency of this fixed price scheme.
It does not imply a failure of representations.
