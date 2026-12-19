import Mathlib

/-! Extracting one coefficient from a product of nonnegative integer
polynomials evaluated at a sufficiently large power of two. -/
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 1200000

def radix : ℕ := 2^144
def digit (x k : ℕ) := x / radix^k % radix
theorem radix_pos : 0 < radix := by unfold radix; positivity

variable {α : Type*} {s : Finset α}

theorem read_any {radix : ℕ} (hr : 0 < radix) (m d : α → ℕ) (k : ℕ) (h : ∑ i ∈ s, m i < radix) :
    (∑ i ∈ s, m i * radix ^ d i) / radix^k % radix = ∑ i ∈ s, if d i = k then m i else 0 := by
  let u := fun i => if d i ≤ k then m i * radix ^ d i else 0
  let v := fun i => if d i < k then m i * radix ^ d i else 0
  have hu : ∑ i ∈ s, u i < radix^(k+1) := by
    rw [pow_succ,mul_comm]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (pow_pos hr k))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold u
    split
    · gcongr
    · exact Nat.zero_le _
  have hv : ∑ i ∈ s, v i < radix^k := by
    cases k with
    | zero => simp [v]
    | succ k =>
      rw [pow_succ,mul_comm]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (pow_pos hr k))
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      unfold v
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
      · exact Nat.zero_le _
  have he : ∑ i ∈ s, m i * radix ^ d i =
      ∑ i ∈ s, u i + (∑ i ∈ s, if d i ≤ k then 0 else m i * radix^(d i-(k+1))) * radix^(k+1) := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold u
    split
    · simp
    · rw [zero_add,mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
  have he' : ∑ i ∈ s, u i =
      ∑ i ∈ s, v i + (∑ i ∈ s, if d i = k then m i else 0)*radix^k := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold u v
    rcases lt_trichotomy (d i) k with h|h|h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne']
  rw [←Nat.mod_mul_right_div_self,←pow_succ,he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu,
    he',Nat.add_mul_div_right _ _ (pow_pos hr _),Nat.div_eq_of_lt hv,zero_add]

theorem read_digit (m d : α → ℕ) (k : ℕ) (h : ∑ i ∈ s, m i < radix) :
    digit (∑ i ∈ s, m i * radix ^ d i) k = ∑ i ∈ s, if d i = k then m i else 0 :=
  read_any radix_pos m d k h

end SignedReflection.Reciprocal.Micro
