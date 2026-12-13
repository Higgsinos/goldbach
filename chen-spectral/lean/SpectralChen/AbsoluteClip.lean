import SpectralChen.AbsoluteProfile

/-!
# Clipping a signed quadratic error

R is the squared distance from zero to a compact interval of scalar
readings. Any point on the interval supplies an upper bound.
-/

noncomputable section
namespace SpectralChen.Absolute

theorem R_le {u v τ : ℝ} (h₁ : -10 ≤ τ) (h₂ : τ ≤ 4) :
    R u v ≤ (u+τ*(v-u))^2 := by
  let w := u+τ*(v-u)
  have hp : min (u-10*(v-u)) (u+4*(v-u)) ≤ w := by
    dsimp only [w]
    rcases le_total 0 (v-u) with hv|hv
    · exact min_le_of_left_le (by linarith [mul_le_mul_of_nonneg_right h₁ hv])
    · exact min_le_of_right_le (by linarith [mul_le_mul_of_nonpos_right h₂ hv])
  have hn : min (-u+10*(v-u)) (-u-4*(v-u)) ≤ -w := by
    dsimp only [w]
    rcases le_total 0 (v-u) with hv|hv
    · exact min_le_of_right_le (by linarith [mul_le_mul_of_nonneg_right h₂ hv])
    · exact min_le_of_left_le (by linarith [mul_le_mul_of_nonpos_right h₁ hv])
  unfold R
  refine le_trans (add_le_add
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hp le_rfl) 2)
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hn le_rfl) 2)) ?_
  change max w 0 ^ 2 + max (-w) 0 ^ 2 ≤ w ^ 2
  rcases le_total 0 w with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

theorem QR_nonneg (u v : ℝ) : 0 ≤ Q u v - R u v := by
  unfold Q
  rw [show 0.3*u+0.7*v = u+0.7*(v-u) by ring]
  exact sub_nonneg.mpr (R_le (by norm_num) (by norm_num))

end SpectralChen.Absolute
