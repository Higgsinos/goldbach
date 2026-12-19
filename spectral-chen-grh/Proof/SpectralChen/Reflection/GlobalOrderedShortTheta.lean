import SpectralChen.Reflection.GlobalOrderedShortGrid
import Chen.Estimates.Common.Reciprocal

/-! Logarithmic mass of short primes at a grid boundary. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal

variable {x a d : ℝ} {y i : ℕ}

theorem theta_base (g : GRH) (ha : 9 ≤ a) (hx : a ≤ x) (hd : 0 ≤ d)
    (he : 0.04*a^2 ≤ d*exp (a/2)) :
    Chebyshev.theta (exp x) ≤ (1+d)*exp x := by
  have hle : x ≤ a*exp ((x-a)/4) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((x-a)/4))
      (show 0 ≤ a by linarith)
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a-4 by linarith)]
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ x) hle 2) (by norm_num : (0:ℝ) ≤ 0.04)
  rw [mul_pow,← exp_nat_mul,← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [mul_assoc,← exp_add,show a/2+↑(2:ℕ)*((x-a)/4) = x/2 by push_cast;ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos (x/2)).le
  have h₄ : exp (x/2)*exp (x/2) = exp x := by rw [← exp_add]; congr 1; ring
  have h := (abs_le.mp (psi_error g (ha.trans hx))).2
  refine (Chebyshev.theta_le_psi _).trans ?_
  rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add] at h
  unfold Chebyshev.psi
  have h₅ : d*(exp (x/2)*exp (x/2)) = d*exp x := by rw [h₄]
  nlinarith only [h,h₃,h₅,
    show 0 ≤ exp (x/2)*x^2 by positivity]

theorem theta (g : GRH) (h : (y:ℝ) ≤ 128*x+i) :
    Chebyshev.theta (exp x) ≤ (density y i:ℝ)/1000 * exp x := by
  unfold density
  split
  · rename_i hi
    have he : 0.04*16^2 ≤ 0.004*exp (16/2) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 8
      rw [← exp_nat_mul] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1004:ℕ):ℝ)/1000 = 1+0.004 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  split
  · rename_i hi
    have he : 0.04*13^2 ≤ 0.011*exp (13/2) := by
      have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
        (by linarith [exp_one_gt_d9] : 2.71 ≤ exp 1) 6)
        (show (1.6:ℝ) ≤ exp 0.5 by
          have hr := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 3
          norm_num [sum_range_succ] at hr; linarith)
        (by norm_num) (by positivity)
      rw [← exp_nat_mul,← exp_add] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1011:ℕ):ℝ)/1000 = 1+0.011 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  split
  · rename_i hi
    have he : 0.04*9^2 ≤ 0.04*exp (9/2) := by
      have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 4)
        (show (1.6:ℝ) ≤ exp 0.5 by
          have hr := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 3
          norm_num [sum_range_succ] at hr; linarith)
        (by norm_num) (by positivity)
      rw [← exp_nat_mul,← exp_add] at h
      norm_num at h ⊢
      linarith
    rw [show (↑(1040:ℕ):ℝ)/1000 = 1+0.04 by norm_num]
    apply theta_base g (by norm_num) _ (by norm_num) he
    have he' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at he'
    linarith
  refine (Chebyshev.theta_le_log4_mul_x (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_lt_d9]

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
