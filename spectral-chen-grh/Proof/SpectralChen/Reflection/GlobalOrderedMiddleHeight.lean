import SpectralChen.Reflection.GlobalOrderedHeight

/-! A single uniform estimate for the second Poisson width. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Middle
open Real SmoothingLimit
open Shift (term weighted euler term_sum sum_two euler_two mass mass_bound log_pi)
variable {q : ℕ} {s L A B : ℝ}

theorem euler_large (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 78 ≤ s) :
    ‖euler χ s t‖ ≤ 0.02 := by
  have he (n : ℕ) : ‖term χ s t n‖ ≤ 0.02 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-((s-2))*log x) ≤ 0.02 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [add_one_le_exp ((s-2)*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-s*log x) ≤ 0.02 * (‖_‖ * exp (-2*log x))
    rw [show -s*log x = -(s-2)*log x + -2*log x by ring,exp_add,mul_left_comm (0.02:ℝ)]
    gcongr
  have h := term_sum χ (by linarith : (1:ℝ)<s) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]


theorem mass_pair [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (grh : smoothlimit_grh) (t : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : B ≤ 0.24)
    (hl : 78 ≤ L) (hl' : L ≤ 88) :
    A*mass χ (3/2) t + B*mass χ L t ≤ (A+B)/2 * log ((q:ℝ)*(4+|t|)) + 0.21 := by
  have h₁ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 2) t
  have h₂ := mass_bound hq hp grh (by linarith : (2:ℝ) ≤ L+1/2) t
  rw [show (2:ℝ)-1/2 = 3/2 by norm_num,show (2:ℝ)+2 = 4 by norm_num] at h₁
  rw [add_sub_cancel_right] at h₂
  have he := log_le_log (by linarith [abs_nonneg t] : (0:ℝ)<L+1/2+2+|t|)
    (show L+1/2+2+|t| ≤ (2:ℝ)^5*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  have hm : mass χ (3/2) t ≤ (log q+log (4+|t|))/2 := by
    linarith only [h₁,log_pi,euler_two χ t]
  have hn : mass χ L t ≤ (log q+log (4+|t|))/2 + 0.85 := by
    linarith only [h₂,he,log_pi,log_two_lt_d9,euler_large χ t (by linarith : 78 ≤ L+1/2)]
  linarith only [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hn hb,hb']

end SpectralChen.Intervals.Rows.Ordered.Middle
