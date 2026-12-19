import SpectralChen.Reflection.GlobalOrderedIntegrated

/-! The Mellin transform of the corrected window is a convex combination
of the first rational kernel and its differences with the higher kernels. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell

def denom (j : ℕ) (τ : ℝ) := shift j τ * shift (j+1) τ
def rational (j : ℕ) (τ : ℝ) := (denom j τ)⁻¹

theorem denom_ne (j : ℕ) (τ : ℝ) : denom j τ ≠ 0 :=
  mul_ne_zero (shift_ne j τ) (shift_ne (j+1) τ)

theorem first_decay (τ : ℝ) : ‖rational 1 τ‖ ≤ (τ^2 + 15/4)⁻¹ := by
  rw [rational,norm_inv]
  refine inv_anti₀ (by positivity) ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [denom,norm_mul,mul_pow,shift_sq,shift_sq]
  push_cast
  nlinarith [sq_nonneg τ]

theorem diff_bound (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) (τ : ℝ) :
    ‖rational 1 τ - rational j τ‖ ≤ ‖rational 1 τ‖ := by
  have hd : ‖denom j τ - denom 1 τ‖ ≤ ‖denom j τ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.normSq_apply,denom,denom,norm_mul,mul_pow,shift_sq,shift_sq]
    interval_cases j <;> norm_num [shift,line,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [sq_nonneg τ,sq_nonneg (τ^2)]
  have h₁ := denom_ne 1 τ
  have h₂ := denom_ne j τ
  have he : rational 1 τ - rational j τ =
      rational 1 τ * ((denom j τ-denom 1 τ)/denom j τ) := by
    unfold rational
    field_simp
  rw [he,norm_mul,norm_div]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((div_le_one (norm_pos_iff.mpr h₂)).mpr hd)

variable (c : Cell)

def combination (f : ℕ → ℂ) :=
  f 1 - 1/(c.b:ℂ)*f 2 - 1/(2*(c.b:ℂ))*f 3 - 1/(3*(c.b:ℂ))*f 4 - 1/(4*(c.b:ℂ))*f 5

theorem convex (τ : ℝ) :
    ‖c.combination (fun j => rational j τ)‖ ≤ ‖rational 1 τ‖ := by
  let a := rational 1 τ
  let u := 1/c.b
  have hb : 0 < c.b := by linarith [c.bmin]
  have hu : 0 ≤ u := by unfold u; positivity
  have hr : 0 ≤ 1-25/12*u := by
    unfold u
    field_simp
    linarith [c.bmin]
  have he : c.combination (fun j => rational j τ) =
      (((((1-25/12*u:ℝ):ℂ)*a + (u:ℂ)*(a-rational 2 τ)) +
        ((u/2:ℝ):ℂ)*(a-rational 3 τ)) + ((u/3:ℝ):ℂ)*(a-rational 4 τ)) +
        ((u/4:ℝ):ℂ)*(a-rational 5 τ) := by
    unfold combination a u
    push_cast
    ring
  have h (x : ℝ) (hx : 0 ≤ x) (z : ℂ) (hz : ‖z‖ ≤ ‖a‖) : ‖(x:ℂ)*z‖ ≤ x*‖a‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hz hx
  have add {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
      ‖x+y‖ ≤ r+s := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [he]
  refine (add (add (add (add (h _ hr a le_rfl)
    (h _ hu _ (diff_bound 2 (by decide) (by decide) τ)))
    (h (u/2) (by positivity) _ (diff_bound 3 (by decide) (by decide) τ)))
    (h (u/3) (by positivity) _ (diff_bound 4 (by decide) (by decide) τ)))
    (h (u/4) (by positivity) _ (diff_bound 5 (by decide) (by decide) τ))).trans_eq ?_
  unfold a
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
