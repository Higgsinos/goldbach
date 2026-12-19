import SpectralChen.Reflection.GlobalOrderedShift
import SpectralChen.Prime.GlobalWindowAverage
/-! The small Euler terms retained before the average over a prime mark. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset EulerFactorBounds
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
set_option maxHeartbeats 1800000

def coeff (n : ℕ) := vonMangoldt n / (n:ℝ)^(243/100:ℝ)
def small := Icc 2 11

theorem coeff_pos (n : ℕ) : 0 ≤ coeff n :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma log_lower {x : ℝ} (hx : 0 < x) (a : ℕ) :
    (a:ℝ)*0.69314718 + 1 - 2^a/x^32 ≤ 32*log x := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < 2^a/x^32)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (show 0.69314718 ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) a)]

lemma coeff_lower {n : ℕ} {a b : ℝ} (hn : 0 < n) (ha : a ≤ vonMangoldt n) (ha₀ : 0 ≤ a)
    (hb : b^100*(n:ℝ)^243 ≤ a^100) :
    b ≤ coeff n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [coeff,le_div_iff₀ (by positivity)]
  apply le_trans _ ha
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) ha₀
  rw [mul_pow,← Real.rpow_mul_natCast hn'.le]
  norm_num
  exact hb

lemma small_lower : 0.292 ≤ ∑ n ∈ small, coeff n := by
  have h2 : 128/1000 ≤ coeff 2 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 2 = 2^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h3 : 76/1000 ≤ coeff 3 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 3 = 3^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h4 : 23/1000 ≤ coeff 4 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 4 = 2^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h5 : 32/1000 ≤ coeff 5 := by
    refine coeff_lower (a:=1608/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 5 = 5^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<5) 74
    norm_num at h
    linarith only [h]
  have h7 : 17/1000 ≤ coeff 7 := by
    refine coeff_lower (a:=1945/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 7 = 7^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<7) 90
    norm_num at h
    linarith only [h]
  have h8 : 4/1000 ≤ coeff 8 := by
    refine coeff_lower (a:=693/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 8 = 2^3 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<2) 32
    norm_num at h
    linarith only [h]
  have h9 : 5/1000 ≤ coeff 9 := by
    refine coeff_lower (a:=10979/10000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 9 = 3^2 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<3) 51
    norm_num at h
    linarith only [h]
  have h11 : 7/1000 ≤ coeff 11 := by
    refine coeff_lower (a:=2397/1000) (by decide) ?_ (by norm_num) (by norm_num)
    rw [show 11 = 11^1 by norm_num,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
    push_cast
    have h := log_lower (by norm_num : (0:ℝ)<11) 111
    norm_num at h
    linarith only [h]
  rw [small,show Icc 2 11 = Ico 2 12 by decide,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]
  linarith only [h2,h3,h4,h5,h7,h8,h9,h11,coeff_pos 6,coeff_pos 10]

end SpectralChen.Intervals.Rows.Quadratic.Mark
