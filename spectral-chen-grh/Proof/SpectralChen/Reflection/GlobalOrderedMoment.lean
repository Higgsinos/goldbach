import SpectralChen.Reflection.GlobalOrderedTail
import Mathlib.Analysis.Real.Pi.Bounds

/-! The numerical constants in T8 follow from the elementary cutoff at 3.
The three coefficients apply simultaneously for all nonnegative C and J. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Moment
open MeasureTheory Real

def major (C J τ : ℝ) := C + J*log (4+|τ|)
def price (C J : ℝ) := 0.259*C^2 + 1.296*C*J + 1.884*J^2

variable {C J : ℝ}

theorem major_pos (hC : 0 ≤ C) (hJ : 0 ≤ J) (x : ℝ) : 0 ≤ major C J x :=
  add_nonneg hC (mul_nonneg hJ (log_nonneg (by linarith [abs_nonneg x])))

theorem major_continuous (C J : ℝ) : Continuous (major C J) := by
  unfold major
  fun_prop (disch := intro x; positivity)

theorem upper (hC : 0 ≤ C) (hJ : 0 ≤ J) (x : ℝ) :
    major C J x ^ 2 * core x ≤ (C+2*J)^2 * core x +
        excess (2*(C+2*J)*J) (J^2) x + excess (2*(C+2*J)*J) (J^2) (-x) := by
  have h7 : log 7 ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hc : 0 ≤ core x := by unfold core; positivity
  by_cases hx : |x| ≤ 3
  · have hp : major C J x ≤ C+2*J := by
      unfold major
      rw [mul_comm 2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7)).trans h7) hJ)
    have h₁ := (abs_le.mp hx).2
    have h₂ : -x ≤ 3 := by linarith [(abs_le.mp hx).1]
    simp only [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) from h₁.not_gt),
      Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) from h₂.not_gt),add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (major_pos hC hJ x) hp 2) hc
  have hx' := not_le.mp hx
  have he : ∀ a b, excess a b x + excess a b (-x) = remainder a b |x| := by
    intro a b
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx' ⊢
      rw [excess,Set.indicator_of_mem (show x ∈ Set.Ioi (3:ℝ) from hx'),
        Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) by simp; linarith),add_zero]
    rw [abs_of_nonpos h] at hx' ⊢
    rw [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) by simp; linarith),
      Set.indicator_of_mem (show -x ∈ Set.Ioi (3:ℝ) from hx'),zero_add]
  rw [add_assoc,he]
  have hl : log (4+|x|) ≤ 2+log (|x|/3) := by
    have hh := log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7*(|x|/3))
    rw [log_mul (by norm_num) (by positivity)] at hh
    exact hh.trans (add_le_add h7 le_rfl)
  have hp : major C J x ≤ C + J * (2 + log (|x|/3)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hJ)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (major_pos hC hJ x) hp 2) hc).trans ?_
  have hh : core x ≤ (|x|^2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [sq_abs]
    linarith
  have hx0 : 0 ≤ log (|x|/3) := log_nonneg ((one_le_div (by norm_num)).mpr hx'.le)
  have hm := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2*(C+2*J)*J*log (|x|/3) + J^2*log (|x|/3)^2)
  rw [remainder,div_eq_mul_inv _ (|x|^2)]
  linarith only [hm]

theorem T8 (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    Integrable (fun τ => major C J τ ^ 2 * core τ) ∧
    (1/(2*π)) * (∫ τ, major C J τ ^ 2 * core τ) ≤ price C J := by
  let a := 2*(C+2*J)*J
  let b := J^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sq_nonneg _
  obtain ⟨hi,he⟩ := excess_integral ha hb
  obtain ⟨hr,hr'⟩ := reflect_integral hi
  have hc := core_integral.1.const_mul ((C+2*J)^2)
  have hu := (hc.add hi).add hr
  have hm : Continuous (fun τ => major C J τ ^ 2 * core τ) := by
    have hm := major_continuous C J
    unfold core
    fun_prop (disch := intro x; positivity)
  have hs := hu.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun τ => by
      rw [Real.norm_of_nonneg (by unfold core; positivity)]
      exact upper hC hJ τ))
  refine ⟨hs,?_⟩
  have h := integral_mono hs hu (upper hC hJ)
  rw [integral_add' (hc.add hi) hr,integral_add' hc hi,integral_const_mul,hr',he] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*π))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left core_integral.2 (sq_nonneg (C+2*J))
  have h₂ : (a+2*b)/π ≤ (a+2*b)/3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  unfold price
  unfold a b at *
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_nonneg hC hJ,sq_nonneg J]

end SpectralChen.Intervals.Rows.Ordered.Moment
