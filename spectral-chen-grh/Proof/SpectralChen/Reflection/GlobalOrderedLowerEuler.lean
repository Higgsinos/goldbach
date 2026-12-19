import SpectralChen.Reflection.GlobalOrderedHeight

/-! A short Euler-series certificate on the line of real part 1.9. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset Filter Shift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
variable {q : ℕ} {x : ℝ}

theorem major_finite : (∑ n ∈ range 10, major n) ≤ 0.50 := by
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



lemma telescope (hx : 0 < x) :
    1 / ((x+1)*√(x+1)) ≤ 2/√x - 2/√(x+1) := by
  let y := √(x+1)
  let z := √x
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  have ht : z ≤ y := sqrt_le_sqrt (by linarith)
  have he : (y-z)*(y+z) = 1 := by
    rw [mul_comm,← sq_sub_sq,show y^2 = x+1 from sq_sqrt (by positivity),
      show z^2 = x from sq_sqrt hx.le]
    ring
  change 1/((x+1)*y) ≤ 2/z-2/y
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < y+z by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left ht hz.le,mul_le_mul_of_nonneg_left ht hy.le,
    show y^2 = x+1 from sq_sqrt (by positivity),congrArg ((x+1)*·) he]

lemma log_frac (hx : 0 < x) :
    log x * exp (-1.9*log x) ≤ 0.92 * (1/(x*√x)) := by
  have h₀ : log x ≤ 0.92 * exp (0.4*log x) := by
    have hh := mul_le_mul_of_nonneg_right exp_one_gt_d9.le (exp_pos (0.4*log x-1)).le
    rw [← exp_add,show 1+(0.4*log x-1) = 0.4*log x by ring] at hh
    linarith only [hh,add_one_le_exp (0.4*log x-1),exp_pos (0.4*log x-1)]
  have he : exp (-1.5*log x) = 1/(x*√x) := by
    apply Real.log_injOn_pos (show exp (-1.5*log x) ∈ Set.Ioi 0 from exp_pos _) (show 0 < 1/(x*√x) by positivity)
    change log (exp (-1.5*log x)) = log (1/(x*√x))
    rw [log_exp,
      log_div one_ne_zero (by positivity),log_one,log_mul hx.ne' (by positivity),log_sqrt hx.le]
    ring
  have h := mul_le_mul_of_nonneg_right h₀ (exp_pos (-1.9*log x)).le
  rwa [mul_assoc (0.92:ℝ),← exp_add,show 0.4*log x + -1.9*log x = -1.5*log x by ring,he] at h


variable (χ : DirichletCharacter ℂ q) (t : ℝ)

lemma small (n : ℕ) (hn : n < 10) :
    ‖term χ 1.9 t n‖ ≤ 1.25 * major n := by
  by_cases he : n = 0
  · subst n; simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient,major]
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero he
  have h : exp (0.1 * log n) ≤ 1.25 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1.25)
    rw [← exp_nat_mul,show ↑(10:ℕ)*(0.1*log n) = log n by push_cast; ring,exp_log hn']
    linarith only [show (n:ℝ) ≤ 9 by exact_mod_cast (show n ≤ 9 by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_two χ t n) (by norm_num : (0:ℝ) ≤ 1.25))
  rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le,
    show -1.9*log n = 0.1*log n + -2*log n by ring,exp_add,mul_left_comm (1.25:ℝ)]
  gcongr

lemma large (n : ℕ) (hn : 1 < n) :
    ‖term χ 1.9 t n‖ ≤ 1.84/√((n:ℝ)-1)-1.84/√(n:ℝ) := by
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

theorem euler_lower : ‖euler χ 1.9 t‖ ≤ 1.24 := by
  have hs := term_sum χ (by norm_num : (1:ℝ)<1.9) t
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum.tendsto_sum_nat ?_)
  have hi (m : ℕ) (hm : 10 ≤ m) :
      (∑ n ∈ range m, ‖term χ 1.9 t n‖) + 1.84/√(↑(m-1:ℕ):ℝ) ≤ 1.24 := by
    induction m,hm using Nat.le_induction with
    | base =>
      have h := sum_le_sum (s:=range 10) (fun n hn => small χ t n (mem_range.mp hn))
      rw [← mul_sum] at h
      norm_num [show √(9:ℝ) = 3 by norm_num]
      linarith only [h,major_finite]
    | succ m hm ih =>
      have hx := large χ t m (by omega)
      rw [sum_range_succ,Nat.succ_sub_one]
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ih
      linarith only [ih,hx]
  filter_upwards [eventually_ge_atTop 10] with m hm
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hi m hm)

end SpectralChen.Intervals.Rows.Ordered.Lower
