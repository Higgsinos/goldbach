import Chen.Estimates.Common.ReciprocalClockData
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Real Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n r b k : ℕ}

def W (s : Finset ℕ) := ∏ p ∈ s, (1 - 1/((p:ℝ)-1))

lemma check_log (hn : 21 ≤ n) (hc : check n b k = true) :
    log n * b ≤ 971150000 := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ)^128/2^k by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (le_sub_iff_add_le.mp h)
  have h₂ : (k*693147181*(2:ℝ)^k + 1000000000*(n:ℝ)^128)*b ≤
      (124307200000000000000 + 1000000000*(b:ℝ))*2^k := by
    unfold check at hc
    exact_mod_cast of_decide_eq_true hc
  have h₃ := mul_le_mul_of_nonneg_right (show log 2 ≤ 0.693147181 by linarith only [log_two_lt_d9])
    (show 0 ≤ (k:ℝ)*2^k*b by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^k by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) b),h₂,h₃]

def weight (t : ℕ) := if t = 19 then (3:ℝ) else log t

lemma W_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 3 ≤ p) : 0 < W s := by
  refine prod_pos (fun p hp => ?_)
  have h : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

lemma W_step (hn : 3 ≤ n) (hr : 0 < r) (h : r*(n-1) ≤ b*(n-2)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, 3 ≤ p) :
    0 < b ∧ (r:ℝ) * W (s.erase n) ≤ b * W s := by
  have hb : 0 < b := by
    by_contra! e
    have h0 : 0 < r*(n-1) := Nat.mul_pos hr (by omega)
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at h
    omega
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (r:ℝ)*(n-1) ≤ b*((n:ℝ)-2) := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)] at h'
    push_cast at h'
    exact h'
  have h₂ : (r:ℝ) ≤ b*(1-1/((n:ℝ)-1)) := by
    have hx₁ : 0 < (n:ℝ)-1 := by linarith
    field_simp
    linarith only [h₁]
  refine ⟨hb,?_⟩
  have h₃ : 0 < W (s.erase n) := W_pos (fun p hp => by
    have := hs p (mem_of_mem_erase hp)
    omega)
  have h₄ := mul_le_mul_of_nonneg_right h₂ h₃.le
  by_cases he : n ∈ s
  · conv_rhs => rw [W, ← mul_prod_erase _ _ he]
    rw [mul_assoc] at h₄
    exact h₄
  · rw [erase_eq_of_notMem he] at h₃ ⊢
    apply mul_le_mul_of_nonneg_right _ h₃.le
    exact h₂.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _
      (div_nonneg zero_le_one (by linarith))))

theorem sound (cs : List ℕ) (hn : Odd n) (hr : 0 < r) (hc : run n r cs = true)
    {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htn : t ≤ n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ n) :
    weight t * r ≤ 971150000 * W s := by
  have ht' : Odd t := by
    rcases ht with rfl | ⟨hp,ht₀⟩
    · exact Nat.odd_iff.mpr (by decide)
    · exact hp.odd_of_ne_two (by omega)
  have hs' : ∀ p ∈ s, Odd p := fun p hp =>
    (hs p hp).1.odd_of_ne_two (by have := (hs p hp).2.1; omega)
  induction cs generalizing n r s with
  | nil =>
    simp only [run,decide_eq_true_eq] at hc
    obtain ⟨rfl,h⟩ := hc
    have ht₀ : t = 19 := by rcases ht with h | h; exact h; omega
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hs p hp; omega)
    rw [ht₀,he]
    norm_num [W,weight]
    exact_mod_cast h
  | cons c cs ih =>
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hn₀, hc⟩,hnext⟩ := hc
    have hodd := Nat.odd_iff.mp hn
    have htodd := Nat.odd_iff.mp ht'
    have hodd' : Odd (n-2) := Nat.odd_iff.mpr (by omega)
    have hprev : ∀ p ∈ s.erase n, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ n-2 := by
      intro p hp
      obtain ⟨hne,hs₀⟩ := mem_erase.mp hp
      have := Nat.odd_iff.mp (hs' p hs₀)
      obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hs p hs₀
      exact ⟨hp₁,hp₂,hp₃,by omega⟩
    rcases hc with ⟨hk,hkn,hd,hb⟩ | ⟨hb,hc⟩
    · have hnp : ¬ n.Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
      have hnt : t ≠ n := by
        intro h
        subst t
        rcases ht with h | h
        · omega
        · exact hnp h.1
      have he := erase_eq_of_notMem (show n ∉ s from fun h => hnp (hs n h).1)
      rw [he] at hprev
      rw [hb] at hnext
      exact ih hodd' hr hnext (by omega) s hprev hs'
    obtain ⟨hb',hw⟩ := W_step (by omega : 3 ≤ n) hr hb (s := s) (fun p hp => by have := (hs p hp).2.1; omega)
    have hbase : weight t * (↑(c / 2048) : ℝ) ≤ 971150000 * W (s.erase n) := by
      by_cases e : t = n
      · have he : s.erase n = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
          by have := hprev p hp; omega)
        rw [he,e,weight,ite_eq_right (by omega : n ≠ 19),W,prod_empty,mul_one]
        exact check_log hn₀ hc
      · exact ih hodd' hb' hnext (by omega) _ hprev (fun _ hp => hs' _ (mem_of_mem_erase hp))
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hb' : (0:ℝ) < (↑(c / 2048) : ℝ))
    linarith only [hw,mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) r)]

theorem small_clock {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htn : t ≤ 16383)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ 16383) :
    weight t ≤ 9.7115 * W s := by
  obtain ⟨cs,hc⟩ := certificate
  have h := sound cs (Nat.odd_iff.mpr (by decide : 16383%2 = 1)) (by decide : 0 < 100000000)
    hc ht htn s hs
  push_cast at h
  linarith only [h]

end SignedReflection.Reciprocal.Clock
