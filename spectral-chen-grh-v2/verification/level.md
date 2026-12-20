# Distribution-level audit of the tensor and reflection inputs

Here $L=\log N$, and a *level* below refers to the entire arithmetic modulus of a character packet at scale $N$. The declarations of `Second.Frames.ModulusAudit` are companion Lean verification theorems for the actual table cutoffs; the remaining proof paths described here are drawn from the single-root positivity dependency list. A conductor may be a proper divisor of that modulus. An estimate of a single primitive character at a given conductor follows from its GRH explicit formula. It does not assert a Bombieri–Vinogradov or Elliott–Halberstam type average over moduli.

## Ordinary tensor source

Let $Q$ denote the physical external mark and $d_A=\prod_{p\in A}p$ the actual squarefree modulus of the inner tensor mode. With $r_p=p-2$, the charged modes are exactly those satisfying

```math
\operatorname{cost}(A)=\sum_{p\in A}\log(r_p+2)=\log d_A\le x.
```

In a compact cell the arithmetic source requires

```math
\log Q+x\le L/2.
```

It proves $\log(Qd_A)=\log Q+\operatorname{cost}(A)\le L/2$, hence **$Qd_A\le\sqrt N$**, before invoking the character price. This bound includes the entire external factor. The same implication in the infinite cell uses

```math
x=0.496L-\log Q,\quad k\le0.004L,\quad
  \operatorname{cost}(A)\le x+k.
```

Thus $\log(Qd_A)\le0.496L+k\le L/2$.

- `Second.Rows.ActualDensity.high_band_price` (`Second/Rows/ActualBand.lean`), `Second.Flow.actual_compact_box` and `Second.Flow.actual_infinite_box` (`Second/Flow/ActualInterface.lean`). The lower-range analogue is `Second.Early.root_level`, used by `Second.Early.very_short_box`, `Second.Early.micro_box` and `Second.Early.forty_box` in `Second/Early/ActualPrice.lean`.

For each individual $\chi\bmod D$, where $D=Qd_A\le\sqrt N$, the primitive conductor $f\mid D$ and its GRH estimate are invoked explicitly:

```math
\left|\sum_{n<N}\Lambda(n)\frac nN(1-\tfrac nN)\chi_*(n)-1_{f=1}N/6\right|
 \le\sqrt N\left(\tfrac{50}{193}\log f-\tfrac1{16}+0.60\,1_{f=1}\right)
 +\tfrac12+(\log f+70)N^{-1/4}.
```

`SignedReflection.Targets.GRH.quadratic` (`Chen/GRH/TrueWindow.lean`) proves this for primitive characters. `SignedReflection.Targets.induced_star` transfers it after the actual prime-chain deletion. `Second.Flow.actual_star_modulus` requires the whole modulus $D\le\sqrt N$, pays the deleted chains and the remainder, and obtains $\sqrt N((50/193)\log D+0.601)$ for each complete actual character. This theorem uses `Second.Flow.double_star_budget` (`Second/Flow/Actual.lean`).

The averaging in `Second.Rows.ActualDensity.band_from_average` is over all characters of one fixed external modulus $Q$. `Second.Rows.ActualDensity.high_uniform_band` applies the single-character result at the one fixed complete modulus $Qd_A$. The averaging factor is exactly $\varphi(Q)$ by character orthogonality. The subsequent sum of marked progression prices uses reciprocal prime weights, such as $1/(q-1)$, after each progression has been estimated. These steps assert neither a cancellation over different moduli nor an enhanced distribution level.

## Full tensor and large modes

The full state space is present, including modes with product larger than $\sqrt N$. The primitive feasibility definition bounds only the charged coefficients. For the rest, the state interval $0\le\rho\le D_0$ is retained.

The actual state cap follows at any positive hit modulus $d$ with the required mark coprimality from the elementary estimate

```math
\sum_{0\le n<N\,,\,d\mid N-n}\operatorname{starWeight}(n)
 \le\frac Nd\frac{\log N}{4}.
```

This merely counts the integers in a nonzero multiple progression, then bounds each weight by $\log N/4$. It remains valid for $d>\sqrt N$ and even $d>N$, when the progression is empty.

- `SpectralChen.Resolvent.integer_ap_cap` (`SpectralChen/Prime/GlobalPrimeHits.lean`), `Second.Rows.ActualDensity.actual_cap` (`Second/Rows/ActualCap.lean`), `Second.Flow.actual_cap_from_v` (`Second/Flow/ActualInterface.lean`).

For $p\notin A$ the positive tilted channel reads

```math
c_A(R_u\rho)=c_A(\rho)-ur_pc_{A\cup\{p\}}(\rho).
```

Its new height is $x-\Delta$, where $\Delta\ge\log p$. A shifted charge therefore implies $\operatorname{cost}(A\cup\{p\})\le x$, so no uncharged coefficient of the original state is invoked. Both channels preserve the full state interval. The affine/multicoordinate propagation uses these two properties and the strictly smaller amplitude $(1+ur_p)e^{-\Delta}<1$. This is the mechanism that reads the full high-dimensional observable without importing a higher-frequency arithmetic estimate.

- `Second.Flow.Feasible`, `Second.Flow.feasible_R`, `Second.Flow.feasible_L` (`Second/Flow/Box.lean`), `Second.Flow.support_affine_segment` (`Second/Flow/Support.lean`). The actual recurrence calls these through `Second.Flow.Compact.packedProfile_valid`.

## External prime and product marks

- For $Q=q$, each compact progression is estimated at a residual clock $(i-j)/K$ where $\log q\le j/K$ and $i/K\le L/2$. This explicitly establishes the total-level inequality at that mark. See `Second.Flow.Compact.compact_marked_charge` (`CompactCharge.lean`).
- For a resolved square mark $Q=q^2$, the price is at $(i-R)/K$ where $2\log q\le R/K$, $R\le i$, $i/K\le L/2$. Thus the entire $q^2d_A$ is within the square-root level. See `Second.Flow.Compact.compact_square_slice` (`CompactSquare.lean`). The remaining squares are charged using the integer progression cap and a reciprocal square-tail sum in `Second.Flow.Compact.square_ap_cap` and `Second.Flow.Compact.compact_square_tail`. The high compact split is at $\log q=Y/2$ by `Second.Flow.Compact.compact_square_high` (`CompactBudget.lean`). The middle split is given by `Second.Flow.Compact.compact_square_mid_early` and `Second.Flow.Compact.compact_square_mid_late` (`CompactMidSquare.lean`). In the infinite cell all square charges use the elementary progression cap and decay, with result $\le10^{-12}$ by `Second.Flow.infinite_square_charge` (`InfiniteAssembly.lean`).
- For the genuine high factor-pair progression $Q=qr$ in the infinite cell, both physical primes lie between $e^{0.089L}$ and $e^{0.135L}$. Hence $\log Q\le0.270L$, so the residual source height $0.496L-\log Q$ is positive. The inner mode is read only up to that height plus the allowance $0.004L$. The actual pair reading $\operatorname{starProgression}(F,qr)/B_*\ge0.54/\varphi(qr)$ is proved by `Second.Flow.infinite_pair_reading` (`InfiniteAssembly.lean`) using `Second.Flow.infinite_F_reading` and the actual infinite box above.

## Reflected frame

Let $d,e$ be actual prime-set column labels. They satisfy $\operatorname{level}(d),\operatorname{level}(e)\le U$. With $l=\operatorname{level}(d\cup e)$, elementary prime-product arithmetic gives $l\le U^2$ by `Second.Frames.level_union_upper` (`Second/Frames/HalfMatrix.lean`). The complete character moduli in the middle reflected Gram are $3l$ and $15l$ (`Second.Frames.middle_joint_bound`, `Second/Frames/MiddleMatrix.lean`). The high and infinite frames use at most $15l$ (`Second.Frames.compact_entry`, `Second/Frames/CompactGram.lean`, and `Second.Frames.half_error_entry`, `Second/Frames/HalfMatrix.lean`).

- **Initial reflected frame, $14\le L<29.125$.** The complete physical residue modulus is the fixed $105=3\cdot5\cdot7$. The discrete Fourier vector is defined on $\mathbb Z/105\mathbb Z$ in `Second.Early.mod105Coeffs` and read by `Second.Early.mod105Synthesis_eq` (`Second/Early/LowFrame.lean`). The actual Gram is `Second.Early.lowGram`; the reflected row satisfies $F_3\le(b\cdot7+\mathrm{lowGram})/B_*$ by `Second.Early.frame_F3_gram105` (`LowGram.lean`). The modulus bound $105\le2^7<e^7\le\sqrt N$ is formally proved in `Second.Frames.ModulusAudit.fixed105_bound`. The long prime-class bin weights are bounded by the certified finite vector
  

```math
\sum_{\substack{p\in S,\ p\bmod105=j\\e^{i/64}<p\le e^{(i+1)/64}}}\frac1p
       \le\frac{\operatorname{lane}(\operatorname{box}(i),j)}{10^{10}}.
```

  These are upper counts from the actual integer candidates, using certificates that either supply a proper divisor for an excluded odd integer or pay its reciprocal as an upper bound. This is `SignedReflection.Reciprocal.Micro.certified` (`Chen/Estimates/Early/ReciprocalMicroBin.lean`) and `SignedReflection.Reciprocal.Micro.box_band` (`ReciprocalMicroBoxes.lean`). The signed unit-vector contraction is applied to these data by `Second.Early.lowSpectral_mass_bound` (`LowSignedMass.lean`). For unclassified reciprocal tails the scalar GRH bound and finite variation are used, in `SignedReflection.Reciprocal.Micro.weighted` (`ReciprocalMicroTail.lean`). These tails have no progression modulus. The source integral upper price is
  

```math
\mathcal L_N[\mathrm{test}(N)]\le\frac b4\frac{N}{E^3}
                \frac{\mathrm{score}(N)}{15}\,\mathrm{mainPay},
    \qquad E=10^{10},
```

  from `Second.Early.low_integral` (`LowSpectralIntegral.lean`). Its physical prices are read by `Second.Early.packet_low_reflected`, `Second.Early.low02_reflected_fee` and `Second.Early.low03_reflected_fee` (`LowPacket.lean`, `LowCoverage.lean`). Thus the first reflected frame uses directed finite arithmetic at modulus 105 and a scalar prime-mass tail. It requires no distribution-in-progressions hypothesis.

- **Short Bessel frame, $29.125\le L<5411/128$.** The actual eight nonzero base blocks have complete base modulus $k\mid1155=3\cdot5\cdot7\cdot11$. The block levels and multiplicities are checked by `Second.Frames.shortBlockSet_level`, `Second.Frames.short_support_image` and `Second.Frames.short_conductors_count` (`Second/Frames/ShortFinal.lean`). The physical column modulus is $l=\operatorname{level}(d\cup e)\le U^2$. The joined characters at modulus $kl$ enter `Second.Frames.full_joint_bound` (`ShortGram.lean`). In particular every modulus is at most $1155U^2$. The stored geometry of each actual short Bessel row requires $U\le W$ and
  

```math
2310W^2\,\mathrm{prec}\le\mathrm{lower}(\mathrm{lo},800).
```

  The verified directed lower exponential bound gives $2310W^2\le e^{\mathrm{lo}/800}\le\sqrt N$. Thus even twice the upper bound for the complete joined modulus is within the square-root range. `Second.Frames.ModulusAudit.short_modulus_bound` proves $1155U^2\le\sqrt N$ from `Second.Early.ShortBesselRow.geometry` (`Second/Early/ShortBesselData.lean`). That geometry is part of every actual short Bessel row's verified certificate. The actual source prices are applied through `Second.Frames.short_source_reflected` (`ShortActual.lean`), `Second.Frames.short_reflected_read` (`ShortFinal.lean`) and `Second.Early.late03_reflected_fee` (`ShortBesselBridge.lean`). The reflected fee uses the complete eight-block energy:
  

```math
F_3\le10^{-7}+\mathrm{shortRatio}(U)\left(M+
              \frac{3b}{2}e^{-a/2}\mathrm{shortEnergy}(U)\right).
```

  The energy is the sum of the directed base-conductor second and fourth moments at the actual union moduli, weighted by the column coefficients. The primitive Mellin input is `SpectralChen.Intervals.Rows.Ordered.Micro.T5'` (`SpectralChen/Reflection/GlobalOrderedMicroBand.lean`), transferred via the individual-character grouped estimate `Second.Frames.complete_group_price`. The finite short Bessel certificate and its actual row matching are in `Second.Early.ShortBesselRows.checked` and `Second.Early.ShortBesselRows.for_actual_row`.

- **Forty frame, $5411/128\le L<56$.** This uses the same reflected base $15$ and complete moduli $3l,15l$ as the middle frame. The same integer cutoff test used below is verified for all 146 actual rows of `Second.Frames.ExactMiddleRow.allLowRows`, and the real result is `Second.Frames.ModulusAudit.low_modulus_bound` (with `Second.Frames.ModulusAudit.low_cutoffs` proving the finite integer checks). It proves $15U^2\le\sqrt N$ for every such row whenever its left endpoint is at most $L$. The source bridge `Second.Frames.forty_reflected_fee` first matches the actual cell against the reflecting table via `Second.Frames.forty_exact_lookup`, then calls the checked physical `Second.Frames.ExactMiddleRow.reflected_row`. The fee read in the common physical row is $F_3\le \mathrm{reflection}/10^{12}+0.0025+\mathrm{inactiveMark}/2$; the inactive term is the separate physical ordinary-factor credit. These declarations are in `Second/Frames/MiddleLowCoverage.lean`.

- **Compact high, $106\le L<4600$.** The actual reflected cutoff is $U=\lfloor e^{H/2}\rfloor$. Each numerical row provides $H+3.402\le a/2$, where $a\le L$ is the true subcell lower endpoint. Since $\log15<3.402$, $15l\le15U^2\le15e^H<e^{a/2}\le\sqrt N$. The directed row hypothesis is read in `Second.Frames.CompactPrincipal.NumericRow.reflected_F3` (`CompactFRowRead.lean`), and the actual long-channel check is `Second.Frames.compactF_allT5` (`CompactFActual.lean`).
- **Middle, $56\le L<106$.** In the actual 212 exact-prefix and 120 analytic-tail reflected cells, with lower endpoint $a=\mathrm{lo}/128$, all 332 stored cutoffs satisfy the exact integer inequality
  

```math
15U^2\,10^{\lfloor\mathrm{lo}/256\rfloor}\le27^{\lfloor\mathrm{lo}/256\rfloor}.
```

  The actual Lean data declarations in `MiddleExactBundle100` through `106` and `MiddleTailBundle00`–`01` are checked by `Second.Frames.ModulusAudit.exact_cutoffs` and `Second.Frames.ModulusAudit.tail_cutoffs`. Because $27/10<e$, the real conversion `Second.Frames.ModulusAudit.cutoff_real` gives $15U^2\le e^{\lfloor a/2\rfloor}\le e^{a/2}\le\sqrt N$. The companion bounds over every member of the two lists are `Second.Frames.ModulusAudit.exact_modulus_bound` and `Second.Frames.ModulusAudit.tail_modulus_bound` (`Second/Frames/ModulusAudit.lean`). The actual row table is paired to the middle cell by `Second.Frames.middle_exact_lookup` and `Second.Frames.mid_reflected_fee` (`MiddleMidCoverage.lean`).
- **Infinite, $L\ge4600$.** $U=\lfloor e^{0.2425L}\rfloor$, hence $15U^2\le15e^{0.485L}<e^{L/2}$. The stronger cube bound $15U^2<e^{0.5L-3}$ is proved in `Second.Frames.half_modulus_bound` (`HalfRectangles.lean`) and the actual column-modulus conclusion is `Second.Frames.half_log_modulus` (`HalfMatrix.lean`).

The long reflected estimates are *individual* primitive twists of the form

```math
\left|\sum_{p\in\mathrm{long}}g_\tau(p)\chi_*(p)\right|
 \le J\log(f(4+|\tau|))+B_1
```

at conductors $f\mid m$, $f\ne1$. Here $m$ is the actual joint column modulus. `SpectralChen.Intervals.Rows.Ordered.Cell.middle_T5` (`SpectralChen/Reflection/GlobalOrderedMiddle.lean`) proves the middle primitive estimate for arbitrary $m$ from the GRH smoothed explicit formula and the prime-power correction. It has no assertion of distribution in prime residue classes, in particular no assertion relative to the length of the shorter long-prime variable. The compact and infinite imprimitive transfers check their additional cube/prime-chain geometry in `Second.Frames.finite_actual_T5` (`CompactFWindow.lean`) and `Second.Frames.cell_T5all` (`HalfRectangles.lean`).

All subsequent character-family norm estimates are at a fixed modulus. In the short and middle reflected branches, `Second.Frames.tensor_long_individual` supplies the per-character long twist and `Second.Frames.complete_group_price` (`GroupedPairBound.lean`) combines the actual primitive-conductor moments, short-prime spacing and Mellin integral. In the compact high and infinite reflected branches the corresponding actual estimates are `Second.Frames.AsymFrame.height_abs_sum_all` and `Second.Frames.AsymFrame.integrated_abs_sum_all` (`AsymInduced.lean`), followed by `Second.Frames.AsymFrame.joint_nonprincipal_bound`. The spacing bound counts integer positions and uses scalar prime counts on real intervals. The Gram and Hilbert–Schmidt bounds sum explicit nonnegative conductor-dependent prices at the actual fixed moduli. They require no uniform discrepancy theorem averaged over moduli.

The audited ordinary and reflected paths from the first spectral interval at $L=14$ through the infinite tail have explicit square-root bounds on every charged complete modulus. Larger product modes and large square-tail marks are handled by the full state interval and the integer-count bound, respectively.
