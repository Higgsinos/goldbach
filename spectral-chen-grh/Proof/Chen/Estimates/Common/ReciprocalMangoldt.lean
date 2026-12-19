import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An elementary first moment, now including all prime powers. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Real Finset
open scoped ArithmeticFunction
set_option maxHeartbeats 600000

variable {m : ℕ} {a b : ℝ}

lemma factorial_identity (m : ℕ) :
    (∑ d ∈ Ioc 0 m, ((m/d:ℕ):ℝ) * Λ d) = ∑ n ∈ Ioc 0 m, log n := by
  have he (d : ℕ) :
      ((m/d:ℕ):ℝ)*Λ d = ∑ n ∈ Ioc 0 m, if d ∣ n then Λ d else 0 := by
    have hs : (Ioc 0 m).filter (fun n => d ∣ n) =
        (range m.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_range,mem_Ioc,Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
      tauto
    rw [← sum_filter,sum_const,nsmul_eq_mul,hs,Nat.card_multiples']
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h,h'⟩ := mem_Ioc.mp hn
  have hs : (Ioc 0 m).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun hs => ⟨hs.2,h.ne'⟩, fun hd =>
      ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h,(Nat.le_of_dvd h hd.1).trans h'⟩,hd.1⟩⟩
  rw [← sum_filter,hs,ArithmeticFunction.vonMangoldt_sum]

def mangoldtMoment (m : ℕ) := ∑ d ∈ Ioc 0 m, Λ d / d

lemma mangoldtMoment_lower (hm : 0 < m) : log m - 1 ≤ mangoldtMoment m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_sub,mul_one,mangoldtMoment,mul_sum]
  apply (le_sum_log_nat m).trans
  rw [← factorial_identity]
  refine sum_le_sum fun d hd => ?_
  have hd₀ := (mem_Ioc.mp hd).1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
  rw [← mul_div_assoc,le_div_iff₀ hd']
  have h : (↑(m/d:ℕ):ℝ)*d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
  linarith only [mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))]

lemma mangoldtMoment_upper (hm : 65536 ≤ m) : mangoldtMoment m ≤ log m + 0.8 := by
  have h : (65536:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have hm₁ : (1:ℝ) ≤ m := by linarith
  have hl : log m ≤ 0.1 * √m := by
    have hs : 256 ≤ √(m:ℝ) := (le_sqrt (by norm_num) hm'.le).mpr (by linarith)
    have hs' := log_le_sub_one_of_pos (show 0 < √(m:ℝ)/128 by positivity)
    rw [log_div (by positivity) (by norm_num),log_sqrt hm'.le, show (128:ℝ) = 2^7 by norm_num,
      log_pow] at hs'
    push_cast at hs'
    linarith only [hs,hs',log_two_lt_d9]
  have hp : Chebyshev.psi m ≤ 1.6*m := by
    have hp := Chebyshev.psi_le hm₁
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at hp
    push_cast at hp
    linarith only [hp,mul_le_mul_of_nonneg_right hl (sqrt_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_right log_two_lt_d9.le hm'.le,sq_sqrt hm'.le,hm']
  have hs := sum_log_le hm₁
  rw [Nat.floor_natCast] at hs
  have he : (m:ℝ)*mangoldtMoment m ≤ (∑ n ∈ Ioc 0 m, log n) + Chebyshev.psi m := by
    rw [mangoldtMoment,mul_sum,← factorial_identity,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd₀ := (mem_Ioc.mp hd).1
    have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
    have hdiv : (m:ℝ) ≤ d*((↑(m/d:ℕ):ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ m hd₀).le
    rw [← mul_div_assoc,div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right hdiv (ArithmeticFunction.vonMangoldt_nonneg (n := d))]
  apply le_of_mul_le_mul_left _ hm'
  have hx : √(m:ℝ) ≤ m := by nlinarith only [sq_sqrt hm'.le,h]
  linarith only [he,hp,hs,hl,hx,h]

lemma square_sum (ha : 17 ≤ a) (hab : a ≤ b) :
    (∑ d ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, Λ d / d) ≤ b-a+1.9 := by
  have hx : 65536 ≤ ⌊exp a⌋₊ := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num)).mp
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    push_cast
    linarith only [ha,log_two_lt_d9]
  have hsub := Nat.floor_mono (exp_le_exp.mpr hab)
  have h₁ := mangoldtMoment_lower (show 0 < ⌊exp a⌋₊ by omega)
  have h₂ := mangoldtMoment_upper (hx.trans hsub)
  have h₃ : log ⌊exp b⌋₊ ≤ b := (log_le_iff_le_exp
    (by exact_mod_cast (show 0 < ⌊exp b⌋₊ by omega))).mpr (Nat.floor_le (exp_pos _).le)
  have h₄ : a - 0.1 ≤ log ⌊exp a⌋₊ := by
    have h₀ : (65536:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast hx
    have h := log_le_sub_one_of_pos (show 0 < exp a/(⌊exp a⌋₊:ℝ) by
      exact div_pos (exp_pos _) (by linarith))
    rw [log_div (exp_pos _).ne' (by linarith),log_exp] at h
    have hh : exp a/(⌊exp a⌋₊:ℝ) ≤ 1.1 :=
      (div_le_iff₀ (by linarith : (0:ℝ)<⌊exp a⌋₊)).mpr (by linarith [Nat.lt_floor_add_one (exp a)])
    linarith only [hh,h]
  have hd : Ioc 0 ⌊exp b⌋₊ \ Ioc 0 ⌊exp a⌋₊ = Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    ext n; simp only [mem_sdiff,mem_Ioc]; omega
  rw [← hd,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hsub)]
  unfold mangoldtMoment at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

end SignedReflection.Reciprocal
