import SpectralChen.Reflection.GlobalOrderedLowerEuler

/-! A short Euler-series certificate on the line of real part 1.83. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real Finset Filter Shift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
variable {q : ℕ} {x : ℝ}

open Lower (telescope major_finite)
lemma log_frac (hx : 0 < x) :
    log x * exp (-1.83*log x) ≤ 1.115 * (1/(x*√x)) := by
  have h₀ : log x ≤ 1.115 * exp (0.33*log x) := by
    have hh := mul_le_mul_of_nonneg_right exp_one_gt_d9.le (exp_pos (0.33*log x-1)).le
    rw [← exp_add,show 1+(0.33*log x-1) = 0.33*log x by ring] at hh
    linarith only [hh,add_one_le_exp (0.33*log x-1),exp_pos (0.33*log x-1)]
  have he : exp (-1.5*log x) = 1/(x*√x) := by
    apply Real.log_injOn_pos (show exp (-1.5*log x) ∈ Set.Ioi 0 from exp_pos _) (show 0 < 1/(x*√x) by positivity)
    change log (exp (-1.5*log x)) = log (1/(x*√x))
    rw [log_exp,
      log_div one_ne_zero (by positivity),log_one,log_mul hx.ne' (by positivity),log_sqrt hx.le]
    ring
  have h := mul_le_mul_of_nonneg_right h₀ (exp_pos (-1.83*log x)).le
  rwa [mul_assoc (1.115:ℝ),← exp_add,show 0.33*log x + -1.83*log x = -1.5*log x by ring,he] at h


variable (χ : DirichletCharacter ℂ q) (t : ℝ)

lemma small (n : ℕ) (hn : n < 10) :
    ‖term χ 1.83 t n‖ ≤ 1.46 * major n := by
  by_cases he : n = 0
  · subst n; simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero he
  have h : exp (0.17 * log n) ≤ 1.46 := by
    apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1.46)
    rw [← exp_nat_mul,show ↑(100:ℕ)*(0.17*log n) = ↑(17:ℕ)*log n by push_cast; ring,exp_nat_mul,exp_log hn']
    refine le_trans (pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ 9 by exact_mod_cast (show n ≤ 9 by omega)) 17) ?_
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_two χ t n) (by norm_num : (0:ℝ) ≤ 1.46))
  rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le,
    show -1.83*log n = 0.17*log n + -2*log n by ring,exp_add,mul_left_comm (1.46:ℝ)]
  gcongr

lemma large (n : ℕ) (hn : 1 < n) :
    ‖term χ 1.83 t n‖ ≤ 2.23/√((n:ℝ)-1)-2.23/√(n:ℝ) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hl : 0 < (n:ℝ)-1 := by linarith
  have h := telescope hl
  rw [sub_add_cancel] at h
  rw [term,weighted,norm_mul,norm_mul,phase_norm,mul_one,SmoothingLimit.smoothlimit_gm_coefficient,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left vonMangoldt_nonneg
    (χ.norm_le_one _)).trans vonMangoldt_le_log) (exp_pos _).le).trans ?_
  refine (log_frac (by linarith : 0 < (n:ℝ))).trans ?_
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem euler_lower : ‖euler χ 1.83 t‖ ≤ 1.474 := by
  have hs := term_sum χ (by norm_num : (1:ℝ)<1.83) t
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum.tendsto_sum_nat ?_)
  have hi (m : ℕ) (hm : 10 ≤ m) :
      (∑ n ∈ range m, ‖term χ 1.83 t n‖) + 2.23/√(↑(m-1:ℕ):ℝ) ≤ 1.474 := by
    induction m,hm using Nat.le_induction with
    | base =>
      have h := sum_le_sum (s:=range 10) (fun n hn => small χ t n (mem_range.mp hn))
      rw [← mul_sum] at h
      norm_num [show √(9:ℝ) = 3 by norm_num]
      linarith only [h,Lower.major_finite]
    | succ m hm ih =>
      have hx := large χ t m (by omega)
      rw [sum_range_succ,Nat.succ_sub_one]
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ih
      linarith only [ih,hx]
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m hm)

end SpectralChen.Intervals.Rows.Ordered.Micro
