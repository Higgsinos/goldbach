import Chen.Estimates.Common.ReciprocalShift

/-! Relative clock above 2^14. The log of the reciprocal product uses
1/(p-2), so both shifts of the integer telescoping tail are charged. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Finset Real

variable {u v : ℝ}
set_option maxHeartbeats 800000

def start := log 16384

lemma start_bounds : 9.704 ≤ start ∧ start ≤ 9.705 := by
  rw [start,show (16384:ℝ) = 2^14 by norm_num, log_pow]
  push_cast
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

lemma lo_exp (hu : start ≤ u) : 16384 ≤ exp u :=
  (log_le_iff_le_exp (by norm_num)).mp hu

lemma point_error (g : GRH) (hu : 9.7 ≤ u) :
    |F (exp u) * psi (exp u) - 1/u| ≤ u * exp (-u/2) / 25 := by
  have hu₀ : 0 < u := by linarith
  have he : exp u = exp (u/2)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-u/2) = (exp (u/2))⁻¹ := by rw [neg_div, exp_neg]
  have h := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  rw [he] at h
  rw [abs_le,F, log_exp, he, hn]
  constructor <;> field_simp <;>
    linarith only [h.1,h.2,show 0 ≤ exp (u/2)*u^2 by positivity]

lemma envelope (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + (0.04*u+0.12)*exp (-u/2) +
      0.04*v*exp (-v/2) + 1/exp u := by
  have hu' : 9.7 ≤ u := by linarith only [hu,start_bounds.1]
  have ha := one_lt_exp_iff.mpr (show 0 < u by linarith)
  have hv : 0 < v := by linarith
  have hi := integral_refined g ha (by rwa [log_exp]) (exp_le_exp.mpr huv)
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,← exp_neg,← neg_div] at hi
  apply le_trans (primes_to_psi hu' huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' (by linarith)]
  linarith only [hi, (abs_le.mp (point_error g hu')).1,
    (abs_le.mp (point_error g (hu'.trans huv))).2]

lemma double_tail {a b : ℝ} (ha : 2 < a) (hb : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ s, (1/((p:ℝ)-2) - 1/(p:ℝ))) ≤ 2/(a-2) - 1/b - 1/(b-1) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    have h₁ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ b)
    have h₂ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ b-1)
    simp only [div_eq_mul_inv] at *
    linarith
  | insert p s hm ih =>
    obtain ⟨h₁,h₂⟩ := hs p (mem_insert_self _ _)
    have h₃ : 0 < (p:ℝ)-1 := by linarith
    have h₄ : ∀ n ∈ s, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ (p:ℝ)-1 := fun n hn =>
      ⟨(hs n (mem_insert_of_mem hn)).1, le_sub_iff_add_le.mpr (by exact_mod_cast hm n hn)⟩
    rw [sum_insert (fun h => (hm p h).false)]
    have hb₁ := one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)) h₂
    have hb₂ := one_div_le_one_div_of_le h₃ (sub_le_sub_right h₂ 1)
    by_cases h : a ≤ (p:ℝ)-1
    · have hi := ih h h₄
      rw [show (p:ℝ)-1-1 = p-2 by ring] at hi
      linarith only [hi,hb₁,hb₂]
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn =>
        h ((h₄ n hn).1.trans (h₄ n hn).2))
      rw [he,sum_empty]
      have h₅ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (sub_le_sub_right h₁ 2)
      have h₆ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ p-1)
      simp only [div_eq_mul_inv] at h₅ h₆ hb₁ hb₂ ⊢
      linarith only [h₅,h₆,hb₁,hb₂]

lemma clock_sum (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (hv : 200 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ log (v/u) + 0.00417 := by
  have hx := lo_exp hu
  have hy := hx.trans (exp_le_exp.mpr huv)
  have ht := double_tail (by linarith : 2 < exp u) (exp_le_exp.mpr huv) s
    (fun p hp => (hs p hp).2)
  rw [sum_sub_distrib] at ht
  have he : (0.04*u+0.12)*exp (-u/2) ≤ 0.5082/128 := by
    have h₀ : exp (start/2) = 128 := by
      rw [← sqrt_exp, start, exp_log (by norm_num)]
      norm_num
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((u-start)/2)) (exp_pos (start/2)).le
    rw [← exp_add, show (u-start)/2 + start/2 = u/2 by ring,h₀] at h
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h,hu,start_bounds.2]
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16384) hx
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ)<16384-2) (sub_le_sub_right hx 2)
  linarith only [ht, envelope g hu huv s hs, he, h₁,h₂,endpoint_small hv,
    show 0 ≤ 1/exp v by positivity, show 0 ≤ 1/(exp v-1) by
      apply div_nonneg zero_le_one; linarith]

end SignedReflection.Reciprocal
