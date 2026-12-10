import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two major-arc replacement inequalities, for density and coefficient. -/

open MeasureTheory

namespace Linnik

theorem coeff_square_error (u v : ℂ) :
    ‖u ^ 2 - v ^ 2‖ ≤ 2 * ‖v‖ * ‖u - v‖ + ‖u - v‖ ^ 2 := by
  rw [show u ^ 2 - v ^ 2 = (2 : ℂ) * v * (u - v) + (u - v) ^ 2 by ring]
  calc
    _ ≤ ‖(2 : ℂ) * v * (u - v)‖ + ‖(u - v) ^ 2‖ := norm_add_le _ _
    _ = _ := by simp only [norm_mul, Complex.norm_two, norm_pow]

theorem density_square_error (u v : ℂ) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * ‖v‖ * ‖u - v‖ + ‖u - v‖ ^ 2 := by
  have hu : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (u - v) v)
  rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖u - v‖ * (‖u - v‖ + ‖v‖ + ‖v‖) :=
      mul_le_mul (abs_norm_sub_norm_le _ _) (add_le_add hu (le_refl ‖v‖))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- Integrate either pointwise replacement error. The overlap integral
can be supplied by the \(L^2\) Cauchy--Schwarz inequality. -/
theorem integrated_arc_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T M : α → ℂ) {error : α → ℝ} {modelSq errorSq : ℝ}
    (herror : Integrable error μ)
    (hprod : Integrable (fun a => ‖M a‖ * ‖T a - M a‖) μ)
    (hsq : Integrable (fun a => ‖T a - M a‖ ^ 2) μ)
    (hpoint : ∀ a, error a ≤ 2 * ‖M a‖ * ‖T a - M a‖ + ‖T a - M a‖ ^ 2)
    (hcross : (∫ a, ‖M a‖ * ‖T a - M a‖ ∂μ) ≤ Real.sqrt (modelSq * errorSq))
    (hsize : (∫ a, ‖T a - M a‖ ^ 2 ∂μ) ≤ errorSq) :
    (∫ a, error a ∂μ) ≤ 2 * Real.sqrt (modelSq * errorSq) + errorSq := by
  have hscaled : Integrable (fun a => 2 * (‖M a‖ * ‖T a - M a‖)) μ :=
    hprod.const_mul _
  calc
    _ ≤ ∫ a, 2 * (‖M a‖ * ‖T a - M a‖) + ‖T a - M a‖ ^ 2 ∂μ :=
      integral_mono herror (hscaled.add hsq) (fun a => by simpa only [mul_assoc] using hpoint a)
    _ = 2 * (∫ a, ‖M a‖ * ‖T a - M a‖ ∂μ) + ∫ a, ‖T a - M a‖ ^ 2 ∂μ := by
      rw [integral_add hscaled hsq, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcross (by norm_num)) hsize

end Linnik
