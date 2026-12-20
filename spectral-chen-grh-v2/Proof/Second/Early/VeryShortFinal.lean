import Second.Early.VeryShortAssembly

/-! The smallest spectral cells use the same physical short response.
The rounded restoration contains every higher base and square endpoint
on the true occupied prime set. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def lossFee02 (row : Row02) : ℕ := ceilNat (scale02*safe02Price logs02 row.root 1 1 0 true) priceScale

def restoreFee02 (row : Row02) : ℕ := ceilNat (3*(3*row.baseCount+55)*(row.left+1)*scale02) (10*row.root*row.root)

theorem very_short_cell_positive (G : GRH) {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16)
    (href : (actualCell02 N row hr hN hu).F₃ ≤ (row.reflection:ℝ)/scale02)
    (hcost : (lossFee02 row:ℝ)/scale02+((ordinaryBook02 row:ℝ)+squareBook02 row)/(2*scale02)+
      (restoreFee02 row:ℝ)/scale02+(tailBook02 row:ℝ)/scale02+(row.reflection:ℝ)/scale02+0.00000001<1-0.00230) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  let c := actualCell02 N row hr hN hu
  let D := (safe02Price logs02 row.root 1 1 0 true:ℝ)/priceScale
  let A := (ordinaryBook02 row:ℝ)/(2*scale02)
  let Q := (squareBook02 row:ℝ)/(2*scale02)
  let R := A+Q
  let F := (row.reflection:ℝ)/scale02
  let T := (tailBook02 row:ℝ)/scale02
  let eps := eh 16384*((3/2)*log N)/(vacant (r Z02) ∅)
  let endCost := (baseCount N:ℝ)*(2*(log N/4)/c.Bstar)
  let restore := ((baseCount N:ℝ)+55+19*(if exp c.Z ≤ 53 then 0 else exp c.Z))*(log N/4)/c.Bstar
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : 0 ≤ A := div_nonneg (Nat.cast_nonneg _) (by norm_num [scale02])
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg _) (by norm_num [scale02])
  have hR : 0 ≤ R := by unfold R; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hEnd : 0 ≤ endCost := by unfold endCost; positivity [c.positiveNorm]
  have hrestore : 0 ≤ restore := by
    unfold restore
    have h : 0 ≤ (if exp c.Z ≤ 53 then 0 else exp c.Z) := by split <;> positivity
    positivity [c.positiveNorm]
  have hε : 0 ≤ eps := by unfold eps eh; rw [vacant02]; positivity
  have hL := very_short_logs hr hl hu
  have hε' : eps ≤ 1/10^12 := by
    unfold eps
    rw [vacant02]
    norm_num [eh]
    linarith only [hL.2]
  have hR' : R ≤ 1 := by
    have hh : 0 ≤ (lossFee02 row:ℝ)/scale02 := by positivity
    have hh' : 0 ≤ (restoreFee02 row:ℝ)/scale02 := by positivity
    unfold R A Q
    unfold F T at *
    have hcost' := hcost
    rw [add_div] at hcost'
    linarith only [hcost',hh,hh',hT,hF]
  have hsmall := mul_le_mul hε' hR' hR (by norm_num : (0:ℝ) ≤ 1/10^12)
  have hOrd := actual_ordinary02 G hr hN he hl hu
  have hSq := actual_square02 G hr hN he hl hu
  have hJ := c.star_diagonal_mark_prices
  change c.starAverage (fun t => c.J t*c.VV t)=_ at hJ
  have hM : activeBand N c.Z c.M=activeBand N c.Z c.Y := rfl
  rw [hM,←add_mul,show cMinus c.θ+2*c.θ=cPlus c.θ by unfold cMinus cPlus; ring] at hJ
  have htheta : 0 ≤ cPlus c.θ := by unfold cPlus; linarith [c.theta_nonneg]
  have hOrd' := mul_le_mul_of_nonneg_left hOrd htheta
  let book := (1+eps)*R+T+endCost
  have hbook : 0 ≤ book := by unfold book; positivity
  have hdiag : c.starAverage (fun t => c.J t*c.VV t) ≤ (1+2*c.θ)*book := by
    change cPlus c.θ*(∑ q∈activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ cPlus c.θ*((1+eps)*(ordinaryBook02 row:ℝ)/scale02) at hOrd'
    have hEq : (ordinaryBook02 row:ℝ)/scale02=2*A := by unfold A; ring
    rw [mul_div_assoc,hEq] at hOrd'
    change (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ (1+eps)*(squareBook02 row:ℝ)/(2*scale02)+T+endCost at hSq
    have hEq' : (squareBook02 row:ℝ)/(2*scale02)=Q := rfl
    rw [mul_div_assoc,hEq'] at hSq
    rw [hJ]
    have hExtra := mul_nonneg (show 0 ≤ 2*c.θ from mul_nonneg (by norm_num) c.theta_nonneg)
      (show 0 ≤ (1+eps)*Q+T+endCost by positivity)
    unfold R book cPlus at *
    nlinarith only [hOrd',hSq,hExtra]
  have hpay := very_short_shared_endpoint hr hN hl hu
  have hev : exp c.Z ≤ 53 := by change exp Z02 ≤ 53; unfold Z02; rw [exp_log (by norm_num : (0:ℝ)<7)]; norm_num
  have hrestore' : restore+endCost ≤ (restoreFee02 row:ℝ)/scale02 := by
    have heq : restore+endCost=(3*(baseCount N:ℝ)+55)*(log N/4)/c.Bstar := by
      unfold restore endCost
      rw [ite_eq_left hev]
      ring
    rw [heq]
    obtain ⟨hR,_⟩ := root02_height hr hl
    have hR' : (0:ℝ)<row.root := by exact_mod_cast hR
    have h := ceilNat_le_real (3*(3*row.baseCount+55)*(row.left+1)*scale02) (10*row.root*row.root) (by positivity [hR])
    refine hpay.trans ?_
    unfold restoreFee02
    apply (le_div_iff₀ (by norm_num [scale02])).mpr
    push_cast at h
    convert h using 1 <;> field_simp [hR'.ne'] <;> ring
  have hD' : D ≤ (lossFee02 row:ℝ)/scale02 := by
    unfold D lossFee02
    apply (le_div_iff₀ (by norm_num [scale02])).mpr
    have h := ceilNat_le_real (scale02*safe02Price logs02 row.root 1 1 0 true) priceScale priceScale_pos
    push_cast at h
    rwa [mul_comm,←mul_div_assoc]
  have hcost' : (lossFee02 row:ℝ)/scale02+R+(restoreFee02 row:ℝ)/scale02+T+F+0.00000001<1-0.00230 := by
    unfold R A Q T F
    rw [←add_div]
    exact hcost
  have hgap : D+16/1000000000000+book+F+restore<1-0.00230 := by
    unfold book
    nlinarith only [hcost',hsmall,hD',hrestore']
  have hp := very_short_plain_lower G hr hN he hl hu
  have hf : 1-(D+16/1000000000000) ≤ c.starAverage c.FF := by
    change 1-16/1000000000000-D ≤ c.starAverage c.FF at hp
    linarith only [hp]
  obtain ⟨hz,hy,hb,hcut,hsize⟩ := parameters02 hr hu
  exact shortCell_positive_of_prices hN hb hz hy hu hcut hsize _ _ _ _
    (by positivity [hD]) hbook hF hrestore hf hdiag href le_rfl hgap

end Second.Early



