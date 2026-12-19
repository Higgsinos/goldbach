import SpectralChen.Reflection.GlobalOrderedPoisson

/-! The trivial-zero progression can be bounded directly by telescoping,
without a Stirling remainder on a translated line. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset

theorem log_sinh {x : ℝ} (hx : 1 ≤ x) :
    log x * √x ≤ x-1 := by
  have h := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ √x by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; simpa))
  have h0 : 0 < x := by linarith
  rw [sinh_eq,exp_neg,exp_log (by positivity),log_sqrt h0.le] at h
  have he := mul_le_mul_of_nonneg_right h (sqrt_nonneg x)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,Real.mul_self_sqrt h0.le,
    inv_mul_cancel₀ (by positivity)] at he
  linarith

theorem log_lower {x : ℝ} (hx : 1 ≤ x) : 2*(x-1)/(x+1) ≤ log x := by
  have h0 : 0 < x+1 := by linarith
  have hl := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hx) h0.le)
    ((div_lt_one h0).mpr (by linarith : x-1 < x+1)) 1
  have he : (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    have hd : 1-(x-1)/(x+1) ≠ 0 := sub_ne_zero.mpr
      ((div_lt_one h0).mpr (by linarith)).ne'
    field_simp
    ring
  rw [he] at hl
  norm_num at hl
  rw [mul_div_assoc]
  linarith

def radial (x t : ℝ) := log (x^2+t^2) / 4
def localLoss (x t : ℝ) := if x < t then 1/t^2 else 0

theorem radial_step {x t : ℝ} (hx : 2 ≤ x) (ht : 0 ≤ t) :
    radial (x+2) t - radial x t ≤ x/(x^2+t^2) + localLoss x t := by
  have hx0 : 0 < x := by linarith
  let D := x^2+t^2
  let r := ((x+2)^2+t^2)/D
  have hD : 0 < D := by unfold D; positivity
  have hr : 1 ≤ r := (one_le_div hD).mpr (by unfold D; linarith)
  have he : radial (x+2) t - radial x t = log r / 4 := by
    unfold radial r D
    rw [log_div (by positivity) (by positivity)]
    ring
  have er : r-1 = 4*(x+1)/D := by unfold r D; field_simp; ring
  rw [he,localLoss]
  split
  · rename_i h
    have h₁ := log_le_sub_one_of_pos (by linarith : 0 < r)
    rw [er] at h₁
    have ht' := hx0.trans h
    have h₂ : 1/D ≤ 1/t^2 := one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
    change log r / 4 ≤ x / D + _
    linarith [show 4*(x+1)/D = 4*(x/D + 1/D) by ring]
  rename_i h
  have htx : t^2 ≤ x^2 := pow_le_pow_left₀ ht (not_lt.mp h) _
  have h₁ : x+1 ≤ √r*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ r)]
    unfold r D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htx (by positivity : 0 ≤ 2*x+1),sq_nonneg x]
  have h₂ := log_sinh hr
  rw [er] at h₂
  rw [add_zero]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √r)
  change log r / 4 * √r ≤ x/D * √r
  have h₃ := div_le_div_of_nonneg_right h₁ hD.le
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem loss_bound {a t : ℝ} (ha : 2 ≤ a) (ht : a < t) :
    radial a t + 1/(2*t) ≤ log (a+1+t)/2 := by
  let r := (a+1+t)^2/(a^2+t^2)
  have ha0 : 0 < a := by linarith
  have ht0 := ha0.trans ht
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < a^2+t^2)).mpr (by nlinarith)
  have hl : 2/t ≤ 2*(r-1)/(r+1) := by
    rw [div_le_div_iff₀ ht0 (by linarith : 0 < r+1)]
    unfold r
    field_simp
    have aux : 0 ≤ (a-2)*(t^2-t-1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith only [aux,mul_le_mul_of_nonneg_left ht.le ha0.le,show 0 ≤ 4*t^2-5*t-5 by nlinarith]
  have h := hl.trans (log_lower hr)
  unfold r at h
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  unfold radial
  rw [show 1/(2*t) = (2/t)/4 by ring]
  linarith

end SpectralChen.Intervals.Rows.Ordered.Shift
