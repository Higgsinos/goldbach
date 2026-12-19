import Mathlib

/-! Kernels for two applications of Abel summation. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Real MeasureTheory

def F (x : ℝ) := 1/(x * log x)
def G (x : ℝ) := (log x + 1)/(x^2 * log x ^ 2)
def H (x : ℝ) := (2*log x ^ 2 + 3*log x + 2)/(x^3 * log x ^ 3)
def M (x : ℝ) := log (log x) - 1/log x
def R (x : ℝ) := M x - G x * (x^2/2) - 0.1/√x
def D (x : ℝ) := H x * (x^2/2) + 0.1/(2*x*√x)

variable {x a b : ℝ}

theorem derivF (hx : 1 < x) : HasDerivAt F (-G x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  convert (hasDerivAt_const x (1:ℝ)).fun_div
    ((hasDerivAt_id' x).mul (hasDerivAt_log hx0.ne')) (by dsimp; positivity) using 1
  · rfl
  dsimp [G]
  field_simp
  ring

theorem derivG (hx : 1 < x) : HasDerivAt G (-H x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have h := hasDerivAt_log hx0.ne'
  convert (h.add_const 1).fun_div
    (((hasDerivAt_id' x).pow 2).mul (h.pow 2)) (by dsimp; positivity) using 1
  · rfl
  dsimp [H]
  field_simp
  ring

theorem derivM (hx : 1 < x) : HasDerivAt M (G x * x) x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have h := hasDerivAt_log hx0.ne'
  convert (h.log hl.ne').sub ((hasDerivAt_const x (1:ℝ)).fun_div h hl.ne') using 1
  · rfl
  dsimp [G]
  field_simp
  ring

theorem derivR (hx : 1 < x) : HasDerivAt R (D x) x := by
  have hx0 : 0 < x := by linarith
  have hs := sqrt_pos.mpr hx0
  convert ((derivM hx).sub ((derivG hx).mul (((hasDerivAt_id' x).pow 2).div_const 2))).sub
    ((hasDerivAt_const x (0.1:ℝ)).fun_div (hasDerivAt_sqrt hx0.ne') hs.ne') using 1
  · rfl
  dsimp [D]
  rw [sq_sqrt hx0.le]
  field_simp
  ring

theorem posG (hx : 1 < x) : 0 < G x := by
  have := log_pos hx
  have : 0 < x := by linarith
  unfold G
  positivity

theorem contG (ha : 1 < a) : ContinuousOn G (Set.Icc a b) :=
  fun _ hx => (derivG (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem contH (ha : 1 < a) : ContinuousOn H (Set.Icc a b) := by
  intro x hx
  have hx' := ha.trans_le hx.1
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx'
  apply ContinuousAt.continuousWithinAt
  unfold H
  fun_prop (disch := positivity)

theorem contD (ha : 1 < a) : ContinuousOn D (Set.Icc a b) := by
  unfold D
  have h₁ : Continuous (fun x : ℝ => x^2/2) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => 2*x*√x) := by fun_prop
  refine ((contH ha).mul h₁.continuousOn).add (continuousOn_const.div h₂.continuousOn ?_)
  intro x hx
  have : 0 < x := by linarith [hx.1]
  change 2*x*√x ≠ 0
  positivity

theorem integral_le_diff {w W V : ℝ → ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Set.Icc a b))
    (hc : ContinuousOn V (Set.Icc a b))
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt W (V x) x)
    (hle : ∀ x ∈ Set.Icc a b, w x ≤ V x) :
    (∫ x in Set.Ioc a b, w x) ≤ W b - W a := by
  have hv := hc.integrableOn_Icc (μ := volume)
  have hv' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv
  have hd' : ∀ x ∈ Set.uIcc a b, HasDerivAt W (V x) x := by rwa [Set.uIcc_of_le hab]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hv',
    intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on (hw.mono_set Set.Ioc_subset_Icc_self)
    (hv.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    (fun x hx => hle x (Set.Ioc_subset_Icc_self hx))

theorem G_cap (hx : 0 < x) (hl : 9 ≤ log x) :
    G x * (x * √x) ≤ 0.2 / √x := by
  have h : 0 < log x := by linarith
  have hs := sqrt_pos.mpr hx
  unfold G
  field_simp
  rw [sq_sqrt hx.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hx.le,
    mul_nonneg (sq_nonneg (log x - 9)) hx.le, hx]

theorem H_cap (hx : 0 < x) (hl : 9 ≤ log x) :
    H x * (x^2/2+0.1*(x*√x)) ≤ D x := by
  have h : 0 < log x := by linarith
  have hs := sqrt_pos.mpr hx
  unfold D
  rw [mul_add]
  apply add_le_add_right
  unfold H
  field_simp
  rw [sq_sqrt hx.le]
  have h1 : 2*(2*log x^2 + 3*log x + 2) ≤ log x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (log x)),
      sq_nonneg (log x - 9), hl]
  nlinarith only [h1, mul_le_mul_of_nonneg_right h1 hx.le]

end SignedReflection.Reciprocal
