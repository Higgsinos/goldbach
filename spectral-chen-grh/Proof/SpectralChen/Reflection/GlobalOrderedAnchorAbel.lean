import SpectralChen.Reflection.GlobalOrderedAnchor

/-! Lower estimate for the reciprocal von Mangoldt sum, by two Abel identities. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a b x v : ℝ}
set_option maxHeartbeats 900000

def low (t : ℝ) := R t - 2*(M t-G t*(t^2/2))
def slope (t : ℝ) := D t - H t*t^2

theorem low_deriv (hx : 1 < x) : HasDerivAt low (slope x) x := by
  convert (derivR hx).sub (((derivM hx).sub
    ((derivG hx).mul (((hasDerivAt_id' x).pow 2).div_const 2))).const_mul 2) using 1
  · rfl
  dsimp [slope]
  ring

theorem integral_lower (g : GRH) (ha : 1 < a) (hl : 9.7 ≤ log a) (hab : a ≤ b) :
    M b - M a - 0.12 / √a ≤ J a b := by
  have ht : ∀ t ∈ Set.Icc a b, 9.7 ≤ log t :=
    fun _ hx => hl.trans (log_le_log (by linarith) hx.1)
  have hi : (∫ t in Set.Ioc a b, -(H t * first t)) ≤ low b-low a := by
    refine integral_le_diff (V:=slope) hab (intH ha).neg
      ((contD ha).sub ((contH ha).mul ((continuousOn_id' _).pow 2)))
      (fun _ hx => low_deriv (ha.trans_le hx.1)) ?_
    intro t hx
    have h₀ : 0 < t := by linarith [hx.1]
    have h₁ := ht t hx
    have hH : 0 ≤ H t := by
      have : 0 < log t := by linarith
      unfold H
      positivity
    have h₂ := (abs_le.mp (first_error g h₀ h₁)).1
    unfold slope
    linarith only [mul_le_mul_of_nonneg_left h₂ hH,H_cap h₀ (by linarith)]
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hb := hl.trans (log_le_log hx hab)
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hx hl)).2 (posG ha).le
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hy hb)).1 (posG (ha.trans_le hab)).le
  rw [abel_two ha hab]
  rw [integral_neg] at hi
  unfold low R at hi
  have c₁ := G_cap hx (by linarith)
  have c₂ := G_cap hy (by linarith)
  simp only [div_eq_mul_inv] at hi c₁ c₂ ⊢
  linarith only [hi,e₁,e₂,c₁,c₂,show 0 ≤ (√b)⁻¹ by positivity]

theorem upper_decay (hv : 19 ≤ v) : v*exp (-v/2) ≤ 0.002 := by
  have ha : 10000 ≤ exp (19/2) := by
    rw [← sqrt_exp,le_sqrt (by norm_num) (by positivity)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 19
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  have h := mul_le_mul ha (add_one_le_exp ((v-19)/2)) (by linarith) (exp_pos _).le
  rw [← exp_add,show (19:ℝ)/2+(v-19)/2=v/2 by ring] at h
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h,hv]

theorem weighted_lower (g : GRH) (hv : 19 ≤ v) :
    log (v/U) - 0.0008 ≤ ∑ n ∈ Ioc 1048576 ⌊exp v⌋₊, F n * Λ n := by
  have hu := bounds
  have hx : exp U = 1048576 := exp_log (by norm_num)
  have ha : 1 < exp U := by rw [hx]; norm_num
  have hab := exp_le_exp.mpr (show U ≤ v by linarith)
  have hi := integral_lower g ha (by rw [log_exp]; linarith) hab
  have hs : exp (U/2) = 1024 := by
    rw [← sqrt_exp,hx]
    norm_num
  have h₁ := (abs_le.mp (point_error g (show 9.7 ≤ U by linarith))).2
  rw [neg_div,exp_neg,hs] at h₁
  have h₂ := (abs_le.mp (point_error g (show 9.7 ≤ v by linarith))).1
  rw [M,M,log_exp,log_exp,sqrt_exp,hs] at hi
  rw [log_div (by linarith) (by linarith)]
  rw [← show ⌊exp U⌋₊ = 1048576 by rw [hx]; norm_num,abel_one ha hab]
  linarith only [hi,h₁,h₂,upper_decay hv,hu.2]

end SpectralChen.Intervals.Rows.Ordered.Anchor
