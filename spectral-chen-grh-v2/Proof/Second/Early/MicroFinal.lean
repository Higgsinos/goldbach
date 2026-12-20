import Second.Early.MicroAssembly
import Second.Flow.CompactSource

/-! The fine-cell comparison combines the actual diagonal and reflected
row with the same short-cell response budget. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem micro_cell_positive (G : GRH) {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hmark : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    (hplain : ((config03Literal g.H false).packedProfile (ticks03.take g.count)).1=true)
    (hc : ∀ l ∈ Ioc (4*row.Z) (min (4*row.Y) 832),checkCore03 l=true)
    (ht : ∀ l ∈ Ioc 832 (4*row.Y),checkTail03 l=true)
    (href : (actualCell03 N g row hg hr hN hl hu).F₃ ≤ (row.reflection:ℝ)/10^10)
    (hcost : let ts := ticks03.take g.count
      let cfg := config03Literal g.H true
      let k := row.lo*2/25
      let i := 4*row.Z
      let j := 4*row.Y
      let J := min j 832
      let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
      let U := (squareCap03 row ts:ℝ)/priceScale
      let A := (∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l)+
        (if 832<j then ((2*err03 j:ℕ):ℝ)/S*W j else 0)
      let Q := ∑ l ∈ Ioc i J,((bins03[l]?.getD (0,0)).2:ℝ)/S*squareOffer03 W U k l
      let B := 36*((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower row.lo 800):ℕ):ℝ)/priceScale+
        (11/10)*((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower (min 416 (2*row.Y)) 32):ℕ):ℝ)/priceScale
      priceAt (config03Literal g.H false) ts true k+(A+Q)/2+U*B+(row.reflection:ℝ)/10^10<1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := actualCell03 N g row hg hr hN hl hu
  let ts := ticks03.take g.count
  let cfg := config03Literal g.H true
  let k := row.lo*2/25
  let i := 4*row.Z
  let j := 4*row.Y
  let J := min j 832
  let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
  let U := (squareCap03 row ts:ℝ)/priceScale
  let A := (∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l)+
    (if 832<j then ((2*err03 j:ℕ):ℝ)/S*W j else 0)
  let Q := ∑ l ∈ Ioc i J,((bins03[l]?.getD (0,0)).2:ℝ)/S*squareOffer03 W U k l
  let R := (A+Q)/2
  let F := (row.reflection:ℝ)/10^10
  let D := priceAt (config03Literal g.H false) ts true k
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  let B := 36*((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower row.lo 800):ℕ):ℝ)/priceScale+
    (11/10)*((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower (min 416 (2*row.Y)) 32):ℕ):ℝ)/priceScale
  let E := (Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar)
  let T := U*(1/(2*(exp ((J:ℝ)/64)-2)))
  let restore := ((baseCount N:ℝ)+55+19*(if exp c.Z≤53 then 0 else exp c.Z))*(log N/4)/c.Bstar
  have hU := actual_U03 hg hr hu
  have hU' : 0 ≤ U := by unfold U; positivity
  have hW : ∀ l,0 ≤ W l := fun l => zero_le_one.trans (packedMajor_one (cfg.packedProfile ts).2 (cfg.H+1) k l)
  have hA : 0 ≤ A := by
    unfold A
    apply add_nonneg (sum_nonneg fun l hl => mul_nonneg (by positivity) (hW l))
    split
    · exact mul_nonneg (by positivity) (hW j)
    · exact le_rfl
  have hQ : 0 ≤ Q := by
    unfold Q
    exact sum_nonneg fun l hl => mul_nonneg (by positivity) (squareOffer03_nonneg hU' hW k l)
  have hD : 0 ≤ D := by unfold D priceAt; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hcost' : D+R+U*B+F<1-0.00230 := hcost
  have hR' : R ≤ 1 := by linarith [mul_nonneg hU' hB]
  obtain ⟨hz,hy,hb,hcut,hsize,hlog,hlog',_,_,_⟩ := micro_parameters hg hr hl hu
  have hv : (0.16:ℝ) ≤ vacant (r c.Z) ∅ := vacant03 (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2
  have hv' : 0 < vacant (r c.Z) ∅ := by linarith
  have hε : 0 ≤ eps := by unfold eps eh; positivity
  have hε' : eps ≤ 1/10^12 := by
    unfold eps
    apply (div_le_iff₀ hv').mpr
    norm_num [eh]
    linarith only [hlog',hv]
  have hsmall := mul_le_mul hε' hR' hR (by norm_num : (0:ℝ)≤1/10^12)
  have hE : 0 ≤ E := by unfold E; positivity [c.positiveNorm]
  have hrest : 0 ≤ restore := by
    unfold restore
    have h : 0≤(if exp c.Z≤53 then 0 else exp c.Z) := by split <;> positivity
    positivity [c.positiveNorm]
  have hZlo := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.1
  have hZY := (geometry03 hg hr).2.2.2.2.1
  have hJ : 160≤J := by unfold J j; omega
  have hJ' : (5:ℝ)/2 ≤ (J:ℝ)/64 := by
    have hh : (160:ℝ)≤J := by exact_mod_cast hJ
    linarith
  have hExp : (4:ℝ) ≤ exp ((J:ℝ)/64) := by
    have h := SpectralChen.Resolvent.Finite.log_bound (x:=4) (a:=5) (b:=2) (by decide) (by decide) (by decide +kernel)
    have h' : log (4:ℝ) ≤ (5:ℝ)/2 := by norm_num at h ⊢; exact h
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<4)).mp (h'.trans hJ')
  have hT : 0 ≤ T := by
    unfold T
    have h : 0 < exp ((J:ℝ)/64)-2 := by linarith
    positivity
  have hTail : T ≤ (11/10)*U*exp (-((J:ℝ)/64)) := by
    unfold T
    have ht : 1/(2*(exp ((J:ℝ)/64)-2)) ≤ (11/10:ℝ)*exp (-((J:ℝ)/64)) := by
      rw [exp_neg,←div_eq_mul_inv]
      apply (div_le_div_iff₀ (by linarith) (exp_pos _)).mpr
      linarith
    exact (mul_le_mul_of_nonneg_left ht hU').trans_eq (by ring)
  have hOrd := actual_ordinary03_bound G hg hr hN he hl hu hmark hc ht
  have hSq := actual_square03_bound G hg hr hN he hl hu hmark hc hU
  have hDg := c.star_diagonal_mark_prices
  change c.starAverage (fun t => c.J t*c.VV t)=_ at hDg
  have hM : activeBand N c.Z c.M=activeBand N c.Z c.Y := rfl
  rw [hM,←add_mul,show cMinus c.θ+2*c.θ=cPlus c.θ by unfold cMinus cPlus; ring] at hDg
  have hord := mul_le_mul_of_nonneg_left hOrd (show 0 ≤ cPlus c.θ by unfold cPlus; linarith [c.theta_nonneg])
  let book := (1+eps)*R+T+(3/2)*E
  have hbook : 0 ≤ book := by unfold book; positivity
  have hdiag : c.starAverage (fun t => c.J t*c.VV t) ≤ (1+2*c.θ)*book := by
    change cPlus c.θ*(∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ cPlus c.θ*((1+eps)*A) at hord
    change (∑ q ∈ activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤
      (1+eps)*Q/2+T+(3/2)*(Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar) at hSq
    rw [show (3/2)*(Nat.sqrt N:ℝ)*(2*(log N/4)/c.Bstar)=(3/2)*E by unfold E; ring] at hSq
    rw [hDg]
    have hExtra := mul_nonneg (show 0≤2*c.θ from mul_nonneg (by norm_num) c.theta_nonneg)
      (show 0≤(1+eps)*Q/2+T+(3/2)*E by positivity)
    unfold book R cPlus at *
    nlinarith only [hord,hSq,hExtra]
  have hEnd := micro_terminal_endpoint hg hr hN hl hu hU
  have hRes := micro_restore_endpoint hg hr hN hl hu hU
  change E ≤ 12*U*exp (-log N/2) at hEnd
  change restore ≤ 12*U*exp (-log N/2) at hRes
  have h1 : exp (-log N/2) ≤ ((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower row.lo 800):ℕ):ℝ)/priceScale := by
    open SpectralChen.Resolvent.Finite in
    have hp := le_ceilNat_mul (priceScale*prec) (lower row.lo 800) (Second.Flow.Compact.expLower_pos _ _)
    have hh := inverse_bound (a:=row.lo) (b:=800) (by decide) hp
    refine (exp_le_exp.mpr (by linarith : -log N/2 ≤ -((row.lo:ℝ)/800))).trans ?_
    exact (le_div_iff₀ priceScale_real_pos).mpr (by simpa [mul_comm] using hh)
  have h2 : exp (-((J:ℝ)/64)) ≤ ((ceilNat (priceScale*SpectralChen.Resolvent.Finite.prec) (SpectralChen.Resolvent.Finite.lower (min 416 (2*row.Y)) 32):ℕ):ℝ)/priceScale := by
    open SpectralChen.Resolvent.Finite in
    have hp := le_ceilNat_mul (priceScale*prec) (lower (min 416 (2*row.Y)) 32) (Second.Flow.Compact.expLower_pos _ _)
    have hh := inverse_bound (a:=min 416 (2*row.Y)) (b:=32) (by decide) hp
    have hEq : J=2*min 416 (2*row.Y) := by unfold J j; omega
    rw [hEq,Nat.cast_mul,Nat.cast_ofNat,show -(2*((min 416 (2*row.Y):ℕ):ℝ)/64)=-((min 416 (2*row.Y):ℕ):ℝ)/32 by ring]
    exact (le_div_iff₀ priceScale_real_pos).mpr (by simpa [mul_comm,neg_div] using hh)
  have h3 : 30*U*exp (-log N/2)+T+6*U*exp (-log N/2) ≤ U*B := by
    have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 36*U by positivity)
    have hh' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (11/10:ℝ)*U by positivity)
    have heq : 30*U*exp (-log N/2)+T+6*U*exp (-log N/2)=36*U*exp (-log N/2)+T := by ring
    rw [heq]
    refine (add_le_add hh (hTail.trans hh')).trans_eq ?_
    unfold B
    ring
  have hUlarge : 5 ≤ U := by
    have hval : vacant (r c.Z) ∅ ≤ 1 := by
      have h := active_ge_vacant N c.Z
      exact h.trans (activeSurvival_le_one N c.Z)
    have hh := div_le_div_of_nonneg_left (show 0≤log N/4 by positivity) hv' hval
    rw [div_one] at hh
    linarith [hh.trans hU]
  have hExp22 : exp (22:ℝ) ≤ 3^22 := by
    have he : exp (1:ℝ) ≤ 3 := by linarith only [exp_one_lt_d9]
    have h := pow_le_pow_left₀ (exp_pos (1:ℝ)).le he 22
    rw [←exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hExpLow : (1/(3:ℝ)^22) ≤ exp (-log N/2) := by
    calc
      _ ≤ 1/exp 22 := one_div_le_one_div_of_le (exp_pos _) hExp22
      _ = exp (-22) := by rw [exp_neg,one_div]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hSpare := mul_le_mul hUlarge hExpLow (by positivity : 0 ≤ 1/(3:ℝ)^22) hU'
  have hgap : D+16/1000000000000+book+F+restore < 1-0.00230 := by
    unfold book
    norm_num at hSpare
    nlinarith only [hcost',hsmall,hEnd,hRes,h3,hSpare]
  have hp := micro_plain_cell_lower G hg hr hN he hl hu hplain
  have hf : 1-(D+16/1000000000000) ≤ c.starAverage c.FF := by
    change 1-16/1000000000000-D ≤ c.starAverage c.FF at hp
    linarith only [hp]
  exact shortCell_positive_of_prices hN hb hz hy hu hcut hsize _ _ _ _
    (by positivity [hD]) hbook hF hrest hf hdiag href le_rfl hgap

end Second.Early
