import Chen.GRH.RightHalf
import Conjectures.Goldbach.RhSchoenfeldPsi
import OnePlusTwoGRH.Release.PrincipalFrozen

/-! Explicit pointwise and integrated estimates for the summatory Mangoldt function. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset OnePlusTwoGRH.Release.Independent
open scoped ArithmeticFunction

def psi (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n
def first (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, (x - n) * Λ n
def rel (u : ℝ) := u^2 * exp (-u/2) / 25

variable {x u v : ℝ}

theorem zeta_rh (g : GRH) : RiemannHypothesis := by
  intro s he hn _
  have h0 : 0 < s.re := lt_of_not_ge (fun h => hn ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp he))
  have h1 : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h he)
  exact g.1 s h0 h1 he

theorem exp_large (hu : 15 ≤ u) : 400 ≤ exp (u/2) := calc
  _ ≤ (2.7:ℝ)^7 := by norm_num
  _ ≤ (exp 1)^7 := by gcongr; linarith only [exp_one_gt_d9]
  _ = exp (↑(7:ℕ)*1) := (exp_nat_mul 1 7).symm
  _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])

theorem sqrt_exp (u : ℝ) : √(exp u) = exp (u/2) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos u), log_exp]
  congr 1
  ring

theorem psi_error (g : GRH) (hu : 9 ≤ u) :
    |psi (exp u) - exp u| ≤ 0.0398 * (exp (u/2) * u^2) := by
  have hl : 73.2 ≤ exp u := by
    calc
      _ ≤ (2.7:ℝ)^5 := by norm_num
      _ ≤ (exp 1)^5 := by gcongr; linarith only [exp_one_gt_d9]
      _ = exp (↑(5:ℕ)*1) := (exp_nat_mul 1 5).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  have h := Conjectures.Goldbach.RhSchoenfeldPsi (zeta_half_plane g.complete) (exp u) hl
  rw [sqrt_exp, log_exp] at h
  rw [psi, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  apply le_trans h
  have h₁ := mul_le_mul_of_nonneg_right schoenfeld_coefficient_le
    (show 0 ≤ exp (u/2) * u^2 by positivity)
  rw [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

theorem first_error (g : GRH) (hx : 0 < x) (hl : 9.7 ≤ log x) :
    |first x - x^2/2| ≤ 0.1*(x * √x) := by
  have hs : 80 ≤ exp (log x/2) := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 80/64 by norm_num)
    rw [log_div (by norm_num) (by norm_num), show (64:ℝ) = 2^6 by norm_num, log_pow] at hh
    apply (log_le_iff_le_exp (by norm_num)).mp
    push_cast at hh
    linarith only [hh, log_two_lt_d9, hl]
  rw [← log_sqrt hx.le, exp_log (sqrt_pos.mpr hx)] at hs
  have hx2 : 2 ≤ x := by nlinarith only [hs, sq_sqrt hx.le]
  have h := PrimitiveQuadratic.primitive_zeta_first_psi_bound (zeta_rh g) x hx2
  rw [first, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ArithmeticFunction.map_zero,
    mul_zero, zero_add, ← Icc_add_one_left_eq_Ioc]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left hs hx.le, hx]

theorem rel_decreasing (hu : 15 ≤ u) (huv : u ≤ v) : rel v ≤ rel u := by
  have h₀ : 0 < u := by linarith
  have h : v ≤ u * exp ((v-u)/4) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp ((v-u)/4)) h₀.le
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr huv), huv]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h₀.le.trans huv) h 2)
    (exp_pos (-v/2)).le
  rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add,
    show (↑(2:ℕ):ℝ)*((v-u)/4)+ -v/2 = -u/2 by push_cast; ring] at h₂
  exact div_le_div_of_nonneg_right h₂ (by norm_num)

theorem psi_uniform (g : GRH) (hu : 15 ≤ u) (hx : exp u ≤ x) :
    psi x ≤ (1 + rel u)*x := by
  have hx₀ := (exp_pos _).trans_le hx
  have huv := (le_log_iff_exp_le hx₀).mpr hx
  have h := (abs_le.mp (psi_error g (by linarith only [hu,huv] : 9 ≤ log x))).2
  rw [exp_log hx₀] at h
  have he : rel (log x) * x = exp (log x/2) * log x^2 / 25 := by
    unfold rel
    have hh : exp (-log x/2) * x = exp (log x/2) := by
      nth_rw 2 [← exp_log hx₀]
      rw [← exp_add]
      congr 1
      ring
    linear_combination (log x^2 / 25) * hh
  linarith only [he,h,mul_le_mul_of_nonneg_right (rel_decreasing hu huv) hx₀.le,
    show 0 ≤ exp (log x/2) * log x^2 by positivity]

end SignedReflection.Reciprocal
