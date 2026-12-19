import SpectralChen.Reflection.GlobalOrderedShift

/-! Absolute bounds for the two Euler series, including all prime powers. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_apply vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Topology

def major (n : ℕ) := vonMangoldt n / (n:ℝ)^2

theorem major_nonneg (n : ℕ) : 0 ≤ major n :=
  div_nonneg vonMangoldt_nonneg (sq_nonneg _)

theorem major_small (n : ℕ) : major n ≤ log n.minFac / (n:ℝ)^2 := by
  unfold major
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [vonMangoldt_apply]
  split
  · exact le_rfl
  exact log_natCast_nonneg _

theorem small_logs (x : ℝ) (hx : 0 < x) (n : ℕ) :
    log x ≤ 0.694*n + x/2^n-1 := by
  have h := log_le_sub_one_of_pos (show 0 < x/2^n by positivity)
  rw [log_div hx.ne' (by positivity),log_pow] at h
  nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem major_finite : (∑ n ∈ range 10, major n) + (log 9+1)/9 ≤ 0.85 := by
  have h := sum_le_sum (s:=range 10) (fun n _ => major_small n)
  norm_num [sum_range_succ, show Nat.minFac 0 = 2 by norm_num,
    show Nat.minFac 1 = 1 by norm_num,
    show Nat.minFac 2 = 2 by norm_num,
    show Nat.minFac 3 = 3 by norm_num,
    show Nat.minFac 4 = 2 by norm_num,
    show Nat.minFac 5 = 5 by norm_num,
    show Nat.minFac 6 = 2 by norm_num,
    show Nat.minFac 7 = 7 by norm_num,
    show Nat.minFac 8 = 2 by norm_num,
    show Nat.minFac 9 = 3 by norm_num] at h ⊢
  linarith only [h,log_two_lt_d9,small_logs 3 (by norm_num) 2,small_logs 5 (by norm_num) 2,
    small_logs 7 (by norm_num) 3,small_logs 9 (by norm_num) 3]

theorem major_step {x : ℝ} (hx : 9 ≤ x) :
    log (x+1)/(x+1)^2 + (log (x+1)+1)/(x+1) ≤ (log x+1)/x := by
  have hx0 : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx0.ne',show (x+1)/x-1=1/x by field_simp;ring] at hl
  have ht := (le_div_iff₀ hx0).mp hl
  have hg := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ x by linarith)
  rw [log_pow] at hg
  norm_num at hg
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x+2),hg,log_two_gt_d9]

theorem major_partial {m : ℕ} (hm : 10 ≤ m) :
    (∑ n ∈ range m, major n) + (log (↑(m-1:ℕ):ℝ)+1)/(↑(m-1:ℕ):ℝ) ≤ 0.85 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num; convert major_finite using 1; norm_num
  | succ m hm ih =>
    have hx : (9:ℝ) ≤ (↑(m-1:ℕ):ℝ) := by exact_mod_cast (show 9 ≤ m-1 by omega)
    have h := major_step hx
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at h
    have ht : major m ≤ log m/(m:ℝ)^2 :=
      div_le_div_of_nonneg_right vonMangoldt_le_log (sq_nonneg _)
    rw [sum_range_succ, Nat.succ_sub_one]
    linarith only [ih,h,ht]

variable {q : ℕ}

theorem term_two (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖term χ 2 t n‖ ≤ major n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [term,weighted,norm_mul,norm_mul,phase_norm,mul_one,SmoothingLimit.smoothlimit_gm_coefficient,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,neg_mul,exp_neg,two_mul,exp_add,exp_log hn0,
    major,div_eq_mul_inv,pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)

theorem sum_two (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ∑' n, ‖term χ 2 t n‖ ≤ 0.85 := by
  refine le_of_tendsto ((term_sum χ (by norm_num : (1:ℝ)<2) t).hasSum.tendsto_sum_nat) ?_
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact (sum_le_sum (fun n _ => term_two χ t n)).trans
    ((le_add_of_nonneg_right (div_nonneg (add_nonneg (log_natCast_nonneg _) zero_le_one)
      (Nat.cast_nonneg _))).trans (major_partial hm))

theorem euler_two (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 2 t‖ ≤ 0.85 :=
  (norm_tsum_le_tsum_norm (term_sum χ (by norm_num : (1:ℝ)<2) t)).trans (sum_two χ t)

theorem euler_large (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 128.5 t‖ ≤ 0.02 := by
  have he (n : ℕ) : ‖term χ 128.5 t n‖ ≤ 0.02 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-(126.5)*log x) ≤ 0.02 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (126.5*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-128.5*log x) ≤ 0.02 * (‖_‖ * exp (-2*log x))
    rw [show -128.5*log x = -126.5*log x + -2*log x by ring,exp_add,mul_left_comm (0.02:ℝ)]
    gcongr
  have h := term_sum χ (by norm_num : (1:ℝ)<128.5) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]

end SpectralChen.Intervals.Rows.Ordered.Shift
