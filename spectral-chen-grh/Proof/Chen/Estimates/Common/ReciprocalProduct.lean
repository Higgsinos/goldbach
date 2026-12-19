import Chen.Estimates.Common.ReciprocalProductData
import Chen.Estimates.Common.ReciprocalClock

noncomputable section
namespace SignedReflection.Reciprocal.Product
open Targets Finset Real Clock SpectralChen.Intervals.Rows

variable {n r : ℕ} {v : ℝ}

lemma sound (ds : List ℕ) (hn : Odd n) (hr : 0 < r) (hc : run n r ds = true)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n) :
    (r:ℝ) ≤ 10000000000 * W s := by
  induction ds generalizing n r s with
  | nil =>
    simp only [run,decide_eq_true_eq] at hc
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hs p hp; omega)
    rw [he,W,prod_empty,mul_one]
    exact_mod_cast hc.2
  | cons d ds ih =>
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hn₀,hc⟩ := hc
    have hodd := Nat.odd_iff.mp hn
    have hodd' : Odd (n-2) := Nat.odd_iff.mpr (by omega)
    have hprev : ∀ p ∈ s.erase n, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n-2 := by
      intro p hp
      obtain ⟨hne,hs₀⟩ := mem_erase.mp hp
      obtain ⟨hp₁,hp₂,hp₃⟩ := hs p hs₀
      have := Nat.odd_iff.mp (hp₁.odd_of_ne_two (by omega))
      exact ⟨hp₁,hp₂,by omega⟩
    split at hc
    · have hb : r*(n-1) ≤ step n r * (n-2) := by
        unfold step
        rw [Nat.mul_comm _ (n-2)]
        have := Nat.div_add_mod (r*(n-1)+(n-3)) (n-2)
        have := Nat.mod_lt (r*(n-1)+(n-3)) (by omega : 0 < n-2)
        omega
      obtain ⟨hb',hw⟩ := W_step hn₀ hr hb (s := s) (fun p hp => (hs p hp).2.1)
      have hi := ih hodd' hb' hc _ hprev
      apply le_of_mul_le_mul_left _ (by exact_mod_cast hb' : (0:ℝ) < step n r)
      linarith only [hw,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) r)]
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨hk,hkn,hd⟩,hj⟩ := hc
      have he : n ∉ s := by
        intro hp
        rcases (Nat.dvd_prime (hs n hp).1).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
      rw [erase_eq_of_notMem he] at hprev
      exact ih hodd' hr hj s hprev

lemma finite_lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ 32767) :
    0.07125 ≤ W s := by
  obtain ⟨cs,hc⟩ := certificate
  have h := sound cs (Nat.odd_iff.mpr (by decide : 32767%2 = 1)) (by decide : 0 < 712500000)
    hc s hs
  push_cast at h
  linarith only [h]

def U := log 32768

lemma U_bounds : 10.397 ≤ U ∧ U ≤ 10.398 := by
  rw [U,show (32768:ℝ) = 2^15 by norm_num, log_pow]
  push_cast
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

lemma endpoint_decay (hv : 15 ≤ v) : v * exp (-v/2) ≤ 0.01 := by
  have h : 1500 ≤ exp (15/2) := calc
    _ ≤ (2.7:ℝ)^7 * 1.5 := by norm_num
    _ ≤ (exp 1)^7 * exp 0.5 := by
      gcongr
      · linarith only [exp_one_gt_d9]
      · linarith only [add_one_le_exp 0.5]
    _ = exp (15/2) := by rw [← exp_nat_mul, ← exp_add]; norm_num
  have h₁ := mul_le_mul h (add_one_le_exp ((v-15)/2)) (by linarith) (exp_pos _).le
  rw [← exp_add,show (15:ℝ)/2 + (v-15)/2 = v/2 by ring] at h₁
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h₁,hv]

lemma large_lower (g : GRH) (hv : 15 ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 32768 ≤ p ∧ (p:ℝ) ≤ exp v) :
    0.9965 * U ≤ v * W s := by
  have hu : start ≤ U := by linarith only [start_bounds.2,U_bounds.1]
  have huv : U ≤ v := by linarith only [U_bounds.2,hv]
  have hx : exp U = 32768 := exp_log (by norm_num)
  have hy := exp_le_exp.mpr huv
  rw [hx] at hy
  have he := envelope g hu huv s (by
    rw [hx]
    exact fun p hp => ⟨(hs p hp).1, by exact_mod_cast (hs p hp).2.1, (hs p hp).2.2⟩)
  rw [hx,neg_div,exp_neg,← div_eq_mul_inv] at he
  have hsqrt : 181 ≤ exp (U/2) := by
    rw [← sqrt_exp,hx,Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have he₀ : (0.04*U+0.12) / exp (U/2) ≤ 0.003 :=
    (div_le_iff₀ (exp_pos _)).mpr (by linarith only [hsqrt,U_bounds.2])
  have htail := double_tail (by norm_num : (2:ℝ)<32768) hy s
    (fun p hp => ⟨by exact_mod_cast (hs p hp).2.1,(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at htail
  have h₃ : ∀ p ∈ s, 3 ≤ p := fun p hp => by have := (hs p hp).2.1; omega
  have hu₀ : 0 < U := by linarith only [U_bounds.1]
  have hv₀ : 0 < v := by linarith only [hv]
  rw [log_div hv₀.ne' hu₀.ne'] at he
  have hprod : exp (-0.0035) * U ≤ v * W s := by
    apply (log_le_log_iff (by positivity) (mul_pos hv₀ (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hu₀.ne',log_exp,log_mul hv₀.ne' (W_pos h₃).ne']
    linarith only [he,he₀,htail,endpoint_decay hv,log_W s h₃,
      show 0 ≤ 1/exp v by positivity, show 0 ≤ 1/(exp v-1) by
        apply div_nonneg zero_le_one; linarith]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-0.0035)] : 0.9965 ≤ exp (-0.0035)) hu₀.le).trans hprod

theorem lower (g : GRH) (hv : 15 ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp v) :
    0.738 ≤ v * W s := by
  let a := s.filter (fun p => p ≤ 32767)
  let b := s.filter (fun p => ¬ p ≤ 32767)
  have h₁ := finite_lower a (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,(hs p h).2.1,h'⟩)
  have h₂ := large_lower g hv b (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,by omega,(hs p h).2.2⟩)
  have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [← he]
  have h₃ := mul_le_mul h₁ h₂ (by linarith only [U_bounds.1]) (by linarith only [h₁])
  linarith only [h₃,U_bounds.1]

theorem V_lower (g : GRH) (hv : 15 ≤ v) (N : ℕ) :
    0.738 / v ≤ V N (exp v) := by
  rw [div_le_iff₀ (by linarith : 0 < v),mul_comm]
  unfold V
  apply lower g hv
  intro p hp
  obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
  exact ⟨h₁,h₂,(Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
    (Nat.floor_le (exp_pos _).le)⟩

#print axioms V_lower
end SignedReflection.Reciprocal.Product
