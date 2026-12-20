# Formula map — ordinary tensor flow and GRH inputs

All source paths below are relative to `Proof`. This map follows the single-root high-range proof from its physical samples to its three final positivity statements. Section 6 records a separate sensitivity theorem whose measured inputs are part of that main proof. Write $L=\log N$, $\eta=50/193$, $u=4989/5000$ and $S=2^{52}$. The symbols $q,r$ in external marks designate actual primes. The number $S$ is the scale used by the integer certificates.

## 1. Physical sample and ordinary response

For $N>0$, set $I_Z=\{p\text{ prime}:3\le p\le e^Z\}$, $r_p=p-2$, and call a coordinate active when $p\nmid N$. The physical state of a sample $t<N$ has an occupied active coordinate exactly when $p\mid N-t$. Auxiliary inactive coordinates are assigned their local trace distribution. The normalized weight of the external marked progression is

```math
W_{N,Z,Q}(t)=\frac{\varphi(Q)}{N/6}\,1_{Q\mid N-t}\,\operatorname{starWeightQ}(N,Z,Q,t).
```

The actual tensor density is the push-forward of this weighted sample. Its prime chains are deleted at the primes up to $e^Z$, the divisors of $N$, and the divisors of $Q$.

- `Second.Rows.ActualDensity.lowPrimes`, `Second.Rows.ActualDensity.r`, `Second.Rows.ActualDensity.active`, `Second.Rows.ActualDensity.hit`, `Second.Rows.ActualDensity.normWeight`, `Second.Rows.ActualDensity.actual` (`Second/Rows/ActualDensity.lean`).
- `Second.Rows.ActualDensity.deletedBases`, `Second.Rows.ActualDensity.starWeightQ_eq` (`Second/Rows/ActualArithmetic.lean`).
- `Second.Rows.ActualDensity.actual_cap` (`Second/Rows/ActualCap.lean`) places the sample density in the bounded real state interval used by the flow.
- `Second.Rows.ActualDensity.normWeight_mass` (`Second/Rows/ActivationRead.lean`) proves $\sum_{t<N}W_{N,Z,Q}(t)\le 3L/2$.

Let $v=\operatorname{activeSurvival}(N,Z)$ and $B_*=(N/6)v$. Both the unmarked term $Q=1$ and marked terms $Q=q,q^2,qr$ have the same readout, with $Q$ coprime to $N$ and its prime factors outside the low interval. The function of the sample is $F(hK(N-t,Z))$ or $V(hK(N-t,Z))$. For $h\ge64$, the signed support price $D$ and the scalar zero-mode error $E$ imply the lower readout

```math
1-E-D\le \frac{\varphi(Q)}{B_*}
   \operatorname{starProgression}_{N,Z,Q}[F(hK)].
```

The upper $V$ readout has a virtual-coordinate correction bounded using $\operatorname{eh}(h)\,(3L/2)/\operatorname{vacant}(r,\varnothing)$. These are exact transfer results using the physical occupation function.

- `Second.Rows.ActualDensity.full_trace_F_eq`, `Second.Rows.ActualDensity.full_trace_V_eq`, `Second.Rows.ActualDensity.F_reading`, `Second.Rows.ActualDensity.V_reading` (`Second/Rows/ActivationRead.lean`).
- `Second.Rows.ActualDensity.virtual_F_measure`, `Second.Rows.ActualDensity.virtual_V_measure` (`Second/Rows/Activation.lean`).
- `Second.Flow.compact_F_reading`, `Second.Flow.compact_V_reading` (`Second/Flow/ActualCompact.lean`) are their high compact instantiations.

The actual matrix-response definitions are `Second.Rows.ModeRow.EC`, `Second.Rows.ModeRow.EB` and `Second.Rows.ModeRow.value` (`Second/Rows/Geometry.lean`). Their evaluation uses `Second.Operators.readC`, `Second.Operators.readB`, `Second.Operators.relative_formula` and `Second.Rows.ModeRow.EC_eval`, `Second.Rows.ModeRow.EB_eval`. The physical mode instances in the main proof are `Second.Rows.HighRows.mode` and `Second.Rows.residueRows`. Independent vector-realization checks are supplied by `Second.Operators.squareMass_highVector`, `Second.Operators.squareMass_residueVector`, `Second.Operators.highSample_value_eq` and `Second.Operators.residueSample_value_eq` (`Second/Operators/Signals.lean`, `Second/Operators/Realization.lean`).

## 2. Full tensor, two channels, and primitive shift

At each coordinate the eigenspaces have weights $r_p/(1+r_p),1/(1+r_p)$ and real eigenvalues $1/r_p,-1$. In the full finite tensor state space, write $Y_A=\prod_{p\in A}Y_p$ and $c_A(\rho)=\operatorname{tr}((\rho-1)Y_A)$. The product trace gives

```math
\operatorname{tr}_p1=1,\quad
 \operatorname{tr}_pY_p=0,\quad
 \operatorname{tr}_pY_p^2=1/r_p.
```

The two positive channels at a coordinate are $R_0$ and $R_u$, represented by

```math
R_u\rho(s)=\sum_{b=0}^1 w_p(b)(1-ur_pY_p(b))\rho(s[p\mapsto b]).
```

For $0\le u<1$ each local weight is strictly positive and its total is one. Consequently $[0,D]$ is preserved pointwise. For $p\notin A$, $c_A(R_u\rho)=c_A(\rho)-ur_pc_{A\cup\{p\}}(\rho)$. For $p\in A$ the resulting coefficient is zero. The centered difference, paired against an observable independent of $p$, is the corresponding primitive derivative times $ur_p$.

- `Second.Flow.eig`, `Second.Flow.weight`, `Second.Flow.trace`, `Second.Flow.mode`, `Second.Flow.coeff`, `Second.Flow.channel`.
- `Second.Flow.local_trace_one`, `Second.Flow.local_trace_eig`, `Second.Flow.tilt_pos`, `Second.Flow.channel_interval`, `Second.Flow.coeff_channel_outside`, `Second.Flow.coeff_channel_inside`, `Second.Flow.channel_difference` (`Second/Flow/Tensor.lean`).

For an admissible state, the full primitive box is

```math
0\le\rho(s)\le D,\quad
 |c_A(\rho)|\le\beta P_x(A)\quad (d_A\le x),
 \quad d_A=\sum_{p\in A}\log(r_p+2),
```

```math
P_x(A)=6e^{-x}\bigl(c+\eta(H/2-x+d_A)\bigr).
```

For a shift $d\ge\log(r_p+2)$, the $R_u$ channel satisfies the shifted box at $x-d$ with amplitude multiplier

```math
a_p(d)=(1+ur_p)e^{-d}<1\qquad (r_p>0,\ 0\le u<1).
```

The unchanged channel $R_0$ satisfies the original box. These statements use every charged coefficient of the tensor.

- `Second.Flow.cost`, `Second.Flow.freqPrice`, `Second.Flow.Feasible`, `Second.Flow.attenuation`, `Second.Flow.attenuation_lt_one`, `Second.Flow.feasible_R`, `Second.Flow.feasible_L` (`Second/Flow/Box.lean`).

For a mixed derivative of the observable along a segment of coordinate amplitudes, suppose the influence is $m_p=w_p/(ur_p)$. With $\sum m_p\le m$, $\sum m_pa_p(d)\le mb$, and $\alpha\ge e^m-1$, an initial directional price $A+\beta B$ and shifted opposite-direction prices $A'+\beta a_p(d)B'$ imply

```math
(A+\alpha(A+A'))+\beta(B+\alpha(B+bB')).
```

The hypotheses include nonnegative coefficients and amplitudes, a finite uniform bound on the segment, and the primitive shift condition at every participating coordinate. The theorem is uniform over all admissible densities, all mixed subsets and all amplitude vectors in the stated intervals. Its proof differentiates the actual finite observable polynomial, uses the two channel identities at every derivative term, and integrates the comparison on the segment.

- `Second.Flow.centered_derivative` (`Second/Flow/Polynomial.lean`), `Second.Flow.SupportBound`, `Second.Flow.support_affine_segment` (`Second/Flow/Support.lean`), `Second.Flow.affine_move_support` (`Second/Flow/ClockBlock.lean`).
- The grid proofs apply this statement through `Second.Flow.Compact.slot_weighted_bound`, `Second.Flow.Compact.BlockGrid.packed_block_support`, `Second.Flow.Compact.packedSlot_valid`, `Second.Flow.Compact.replay_valid` and `Second.Flow.Compact.packedProfile_valid`. The weighted attenuation input is proved in `Second.Flow.weighted_slot_coarse` and `Second.Flow.weighted_slot_exact` (`Second/Flow/SlotPrice.lean`).

## 3. Actual character conductors and GRH inputs

The spectral hypothesis is `SignedReflection.Targets.GRH` (`Chen/GRH/CriticalStrip.lean`). It requires the zeros of zeta in the open critical strip and the zeros there of each nonprincipal primitive Dirichlet $L$-function to have real part $1/2$. No restriction to a finite conductor interval is placed on this hypothesis.

The explicit quadratic transform and its centered primitive estimate are

```math
\mathcal Q_N(\chi)=\sum_{n<N}\Lambda(n)\frac nN(1-\tfrac nN)\chi(n),
```

```math
|\mathcal Q_N(\chi)-1_{f=1}N/6|
 \le \sqrt N\left(\eta\log f-\tfrac1{16}+0.60\,1_{f=1}\right)
     +\tfrac12+(\log f+70)N^{-1/4}.
```

Here $N>0$, $f>0$ and $\chi$ is primitive of conductor $f$. The Lean transformation identifies the physical finite sum with the corresponding Mellin moment, including the vanishing endpoints.

- `SpectralChen.Intervals.Rows.Quadratic.kernel`, `SpectralChen.Intervals.Rows.Quadratic.Q`, `SpectralChen.Intervals.Rows.Quadratic.C` (`SpectralChen/Prime/GlobalWindow.lean`).
- `SignedReflection.Targets.Q_eq_closed`, `SignedReflection.Targets.GRH.quadratic` (`Chen/GRH/TrueWindow.lean`), using `PrimitiveQuadraticBound.primitive_quad_all_real` (`BetaSharp.lean`) and `OnePlusTwoGRH.Release.Independent.principal_zeta_from_grh` for the principal frequency.

For any character $\chi$ at actual complete modulus $d\le\sqrt N$, its primitive conductor $f\mid d$ enters that theorem via `SignedReflection.Targets.induced_star` (`Chen/GRH/TrueProgression.lean`). If $L\ge42$, the deleted set contains all prime divisors of $d$ and has cardinal at most $e^{L/10}+2L+2$, then

```math
|\operatorname{transform}(\operatorname{starWeight},\chi)-1_{f=1}N/6|
 \le\sqrt N(\eta\log d+0.601).
```

The extra $0.001\sqrt N$ absorbs the explicit-formula remainder and the deleted chains.

- `Second.Flow.double_star_budget` and `Second.Flow.actual_star_modulus` (`Second/Flow/Actual.lean`).

The active product mode $A$ has physically squarefree inner modulus $d=\prod_{p\in A}p=e^{d_A}$. A mark has complete outer modulus $Q$. The actual packet consists of the characters at $d$ in the local eigenfunction expansion and all outer characters at $Q$. Under unit-modulus and coprimality hypotheses $(N,Q)=(Q,d)=1$, all terms are bounded at the joint modulus $Qd$ and the outer average is divided by $\varphi(Q)$. Thus for $Qd\le\sqrt N$ the normalized packet price is

```math
\frac{\varphi(Q)}{N/6}\sqrt N\,(\eta\log(Qd)+0.601).
```

The empty mode has the normalized principal center. Every character of a nonempty inner packet on active coordinates is nonprincipal, so it has zero principal center. A nonempty mode meeting a virtual inactive coordinate has zero centered coefficient. With $Z\le L/10$, at most two prime factors of $Q$, all above $e^Z$, and $\log Q+x\le L/2$, the bound gives the primitive box at height $x$.

- `Second.Rows.ActualDensity.band_from_average`, `Second.Rows.ActualDensity.high_uniform_band`, `Second.Rows.ActualDensity.high_band_price` (`Second/Rows/ActualBand.lean`).
- `Second.Rows.ActualDensity.coeff_price` and `Second.Rows.ActualDensity.feasible_of_bands` (`Second/Rows/ActualDensity.lean`), using the actual packets `Second.Rows.eig_band` and `Second.Rows.list_eig_band` (`Second/Rows/CharacterModes.lean`).

Reflection uses a further primitive Mellin price. The long smoothed factors are bounded by $J\log(f(4+|\tau|))+B_1$ for every real $\tau$ and each nonprincipal primitive conductor $f$ dividing the actual modulus (`SpectralChen.Intervals.Rows.Ordered.Cell.T5`, `SpectralChen/Reflection/GlobalOrderedBound.lean`). In the compact high window the actual instance is $J=0.5,B_1=0.60$, with $h=1/64$, $35.8\le\mathrm{lo}$, $Y\le U$, $\mathrm{hi}\le1.81\mathrm{lo}$, $H+3.402<3\mathrm{lo}$ and modulus at most $15e^H$.

- `Second.Frames.compactF_allT5`, `Second.Frames.compactF_actual_mass` (`Second/Frames/CompactFActual.lean`). The compact reflected mass bound is
  

```math
\frac{\mathcal L_N[\mathrm{reflectedPrime}(N,U)]}{(N/6)V(N,z)}
  \le \frac{1.322Z}{0.738(\log U+2.03)}
    \frac{M+6b\,\mathrm{Moment.price}(0.60+0.5(H+3.402),0.5)e^{H-a/2}
    \sqrt{0.17^2\sigma+0.12e^{b-2Y-H}\mathrm{compactHS}(U)}}
    {(1-3/(z-1))^2}.
```

  The hypotheses include the actual geometry above, $a\le L\le b$, $Z\ge9.875$, $z\ge19000$, $U\ge16000000$, $U^2\le e^H$, and the proved principal-density/short-prime mass bounds $M$ and $\sigma$.
- For middle reflection, `Second.Frames.middle_reflected_actual`, `Second.Frames.middle_joint_bound` and `Second.Frames.complete_group_price` use actual grouped characters. The conductor of a lift divides the product of its primitive base conductor and the actual lifting modulus, via `Second.Frames.lift_conductor_dvd` in `Second/Frames/ConductorBlocks.lean`. The conductor-weighted second and fourth moments enter `Second.Frames.middle_mean_bound` (`Second/Frames/MiddleDelta.lean`) through `Second.Frames.meanPrice_radical` and `Second.Frames.phiWeight_split_bound` (`DiagonalAggregate.lean`, `MiddleTriple.lean`). More explicitly, for coprime odd-product moduli $k,l$, with long factors coprime to $kl$, define $C(\psi)=B+J\log\mathrm{cond}(\psi)$ at the base modulus $k$. If
  

```math
\sum_{\psi\bmod k}C(\psi)^2\le\varphi(k)R_2^2,\qquad
  \sum_{\psi\bmod k}C(\psi)^4\le\varphi(k)R_4^2,
```

  then `Second.Frames.complete_group_price` bounds the full nonprincipal joint-character mass by
  

```math
\frac b4\varphi(kl)\,\mathrm{cost}(N,kl)\sqrt N
  [\mathrm{Moment.price}(R_2+J\log l,J)+0.259\max(0,R_4-R_2^2)].
```

  This uses the actual $T5$ assumption and nonnegative $J,B,R_2,R_4$. The ensuing column mean readout is the sum of $\phiWeight(g)\phiWeight(j)\phiWeight(k)\,\mathrm{splitMajor}(\mathrm{level}(g)\mathrm{level}(j)\mathrm{level}(k))$ over labeled triples satisfying $\mathrm{level}(g)\mathrm{level}(j),\mathrm{level}(g)\mathrm{level}(k)\le U$, divided by the column squared mass. This is precisely the bound in `Second.Frames.middle_mean_bound`.

## 4. Compact certificates and physical combined comparisons

The ordinary integer certificates retain two affine coefficients $(a_0,a_1)$, so that a valid price is $(a_0+\beta a_1)/S$. A move with $\alpha\le m/S$ and weighted attenuation at most $b/S$ uses upward-rounded coefficients. For the direct affine move they are

```math
a_0+\lceil m(a_0+c_0)/S\rceil,\qquad
 a_1+\lceil m(a_1S+bc_1)/S^2\rceil.
```

The packed implementation may further round upward using $\lceil bc_1/S\rceil$ inside the second ceiling. Both coordinates of the same chosen price are retained. The coordinate mass bounds and shifted attenuations are established against the actual set of primes, including its partial endpoint block.

- `Second.Flow.AffineNat.eval`, `Second.Flow.AffineNat.move`, `Second.Flow.AffineNat.move_eval` (`Second/Flow/GridPrice.lean`).
- `Second.Flow.Compact.packedProfile_valid` (`Second/Flow/CompactProfile.lean`) assumes $H\le4600$, $K\mid32$, $K>0$, resolution $k\in\{1,2,4,8\}$ with even $H$ when $k=1$, $Z=e/K\in[4.875,460]$, the specified first 29 prime clocks, and a true certificate check.

For $h=16384$, $42\le L\le H$, $Z\le L/10$, and $\log Q+i/K\le L/2$, the final integer price $D$ at lane $\lfloor ik/K\rfloor$ gives

```math
1-16\cdot10^{-12}-D/S\le \varphi(Q)\operatorname{starProgression}[F]/B_*,
\quad
 \varphi(Q)\operatorname{starProgression}[V]/B_*\le1+D/S+2\cdot10^{-13},
```

using the respective signed lanes and the actual external-mark hypotheses. The cumulative one-mark price is the integer weighted sum

```math
A=\sum_{e<j\le y}\mathrm{tick}(K,j)[S+D_+(i-j)]
   +\mathrm{extra}(K,y)[S+D_+(i-y)].
```

- `Second.Flow.Compact.compact_profile_F`, `Second.Flow.Compact.compact_profile_V`, `Second.Flow.Compact.packedPriceAt`, `Second.Flow.Compact.packedTagNum` (`Second/Flow/CompactProfile.lean`).
- `Second.Flow.Compact.cell_prices` and `Second.Flow.Compact.cell_prices_middle` (`ProfileTable.lean`, `ProfileMiddleTable.lean`) read the verified profiles. The square-mark price is handled separately by `Second.Flow.Compact.compact_square_high` (`CompactBudget.lean`), `Second.Flow.Compact.compact_square_mid_early` and `Second.Flow.Compact.compact_square_mid_late` (`CompactMidSquare.lean`).

For $106\le L<4600$, the physical subcell uses its own upper endpoint $b$, $M=\max(Z,b/2-Y)$, $h=16384$, and the short positive response. The one-mark price is inherited from its mother profile on the proved monotonic domain. Its square-mark budget is $0.000640201$. The ordinary estimate gives

```math
\overline F\ge1-16\cdot10^{-12}-D_-/S,\qquad
 \overline{JV}\le(1+2\theta)\left[\frac{(1+2\cdot10^{-13})A}{2S^2}+0.000640201\right],
 \quad13\,\mathrm{restore}\le1/50000.
```

The reflected fee $f/10^9$ is read from the same physical subcell. Its actual proof is `Second.Frames.CompactPrincipal.NumericRow.reflected_F3` (`Second/Frames/CompactFRowRead.lean`). The exact integer check `Second.Flow.Compact.highGap` is equivalent to the strict inequality

```math
(16\cdot10^{-12}+D_-/S)
 +\frac{(1+2\cdot10^{-13})A}{2S^2}+0.000640201
 +f/10^9+1/50000 < 1-0.00230.
```

Coverage and geometry are proved in `Second.Flow.Compact.highPairs_cover`, `Second.Flow.Compact.highPair_read`, with this real inequality read by `Second.Flow.Compact.highGap_real` (`Second/Flow/HighPairs.lean`). The two main physical estimates are `Second.Flow.Compact.compact_ordinary_prices` (`CompactOrdinary.lean`) and `Second.Flow.Compact.shortPhysical_positive` (`CompactShort.lean`).

The resulting positivity theorem is `Second.Flow.Compact.compact_high_positive` (`HighFinal.lean`), obtained through `Second.Flow.Compact.compact_high_positive_of_prices` (`HighFinalCore.lean`). It needs only GRH, positive even $N$ and the stated logarithmic interval.

For $56\le L<106$, the analogous physical comparison uses the actual middle reflected fee

```math
F_3\le f/10^9+\begin{cases}\operatorname{inactiveCredit}(N,Z,Y)/2,&b\le67,\\0,&b>67.\end{cases}
```

The additional conditional term is canceled in the ordinary middle comparison using the actual inactive-factor credit $\operatorname{inactiveCredit}=\sum_{Z<\log q\le Y,\ q\mid N}1/(q-1)$ from `Second.Flow.Compact.inactiveCredit` and `Second.Flow.Compact.compact_credit_book` (`CompactCreditBudget.lean`). The reflected input of `Second.Flow.Compact.compact_mid_positive_of_reflection` (`MidFinal.lean`) is supplied by `Second.Frames.mid_reflected_fee` (`Second/Frames/MiddleMidCoverage.lean`), with the same $1/128$ cell endpoints. `Second.Flow.Compact.compact_mid_positive_of_prices` (`MidFinalCore.lean`) performs the combined row comparison.

## 5. Infinite tail and actual two-mark spectral input

For $L\ge4600$ use $Z=0.089L$, $M=L/6$, $Y=L/3$, $b=L$, $h=L^2$, $\theta=0.001675$ and the physical factor-pair window ending at $0.135L$. The infinite primitive box prices every $A$ with $d_A\le x+k$, where $0\le k\le0.004L$, by

```math
\beta\,6e^{-0.004L-x}\bigl(0.601+\eta(0.496L-x+d_A)\bigr).
```

This is the same full-tensor box with rescaled amplitude $\beta e^{k-0.004L}$, height $2(0.496L+k)$, and clock height $x+k$. The two channel inequalities transfer exactly.

- `Second.Flow.infinitePrice`, `Second.Flow.infinite_feasible_pos` (`Second/Flow/Infinite.lean`). The proof of the infinite price specializes the ordinary channel comparison through `Second.Flow.infinite_support_pos`, `Second.Flow.infinite_normalized_update`, `Second.Flow.infinite_singleton` and `Second.Flow.infinite_grid_support`.
- `Second.Flow.actual_infinite_box` (`Second/Flow/ActualInterface.lean`) gives this box for the actual starred measures, at $x=0.496L-\log Q\ge0$, with the external-mark hypotheses, $Z\le L/10$, and $(3L/2)/v\le L^2$ for a positive lower bound $v\le\operatorname{vacant}(r,\varnothing)$. The specialization is `Second.Flow.infinite_actual_price` (`Second/Flow/ActualInfinite.lean`).

For the physical infinite row, the actual price results used in the final comparison are

```math
\overline F\ge1-0.000616,\qquad
 \sum_{Z<\log q\le Y,\ q\ \mathrm{prime},\ q\nmid N}\max(0,\operatorname{markedV}(q))\le2(0.797726086),
 \qquad \overline{JV}\le0.8005.
```

The square-mark contribution is bounded by $10^{-12}$. These use `Second.Flow.infinite_unmarked`, `Second.Flow.infinite_mark_sum` (`InfiniteMarks.lean`) and `Second.Flow.infinite_square_charge` (`InfiniteAssembly.lean`). For distinct actual primes $q,r$ in the factor-pair window the progression result is $\operatorname{starNormProgression}(F,qr)\ge0.54/\varphi(qr)$ by `Second.Flow.infinite_pair_reading`. Through the actual factor-pair skew estimate this gives the nonnegative high signal average $\overline{C_{\rm mass}F}\ge0$ by `Second.Flow.infinite_pair_nonneg`. The pair progression readout here is the unscaled progression divided by $B_*$. The restoration error $\mathrm{restore}=(L/4)(\lfloor\sqrt N\rfloor+e^Z+1)/B_*$ is at most $10^{-20}$ by `Second.Flow.infinite_restoring` and the separate `Second.Rows.Cell.diagonal_restore` bound (`Second/Rows/Assembly.lean`) is used in `Second.Flow.infinite_cell_positive`.

The genuine F and G reflected rows obey $F_3\le0.190$, $G_3\le0.25$ ($L\ge4600$, even $N$, above geometry and normalization). These are `Second.Frames.halfF_row_bound` and `Second.Frames.halfG_row_bound` (`Second/Frames/HalfFinal.lean`), obtained from the actual frame mass, its Mellin estimates, and endpoint correction. The same physical row receives the ordinary, reflected, pair, and restoration bounds in `Second.Flow.infinite_cell_positive` (`Second/Flow/InfiniteAssembly.lean`). The constructed row is `Second.Flow.infiniteCell`. The final theorem `Second.Flow.infinite_positive` states $R_1(N)+R_2(N)>0$ for every positive even $N$ with $\log N\ge4600$, under GRH.

## 6. Independent contraction sensitivity theorem on the actual proof cell

The paired cell $[122.25,122.5)$ occurs in `highPairs`. Its ordinary data have $H=132,K=32,k=8$, root clock 1952, endpoint 364, and Y-mark clock 1320. Its physical reflected fee is $205613321/10^9$. The comparison fixes this geometry, fee, the common state through tick 249, and all remaining charges. It changes only the attenuation in ticks 250–364 and at the final partial tick, replacing the measured factor by one for the control.

`Second.Flow.Compact.ResponseTest.measured_is_actual` proves that reading the measured recurrence reproduces the exact ordinary outputs in this member of `highPairs`. `Second.Flow.Compact.ResponseTest.gap_iff` identifies the comparison with the actual integer gap formula. `Second.Flow.Compact.ResponseTest.contraction_changes_sign` proves the actual row passes and the same row with this contraction removed fails the strict numerical criterion. These declarations are in `Second/Sensitivity.lean`; the checked recurrence and opposite margins are in `Second/TransferAblation.lean` and its imported witness modules. In the common scaled comparison the measured margin exceeds 418 ppm and the control margin falls below -200 ppm.

The verified ordinary input to the measured branch is the same group-02 profile used in the main proof. Its single-root declaration body contains `Second.Flow.Compact.Data02.verified`, `Second.Flow.Compact.Data02.segment014`, `Second.Flow.Compact.Data02.first014`, `Second.Flow.Compact.Data02.terminal014` and the exact lane recurrence and terminal requests in that segment. The separate sensitivity result establishes the change of sign of the proof inequality at a used physical parameter.
