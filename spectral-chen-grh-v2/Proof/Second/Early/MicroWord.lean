import Second.Flow.PackedWeighted
import Second.Flow.PackedLiteral
import Second.Early.MicroNumeric

/-! Contiguous windows of radix words represent the exact integer
reciprocal charges. The lower-lane mass bound excludes carries. -/
namespace Second.Early
open Finset SpectralChen.Lanes Second.Flow.Compact
open scoped Classical

set_option maxRecDepth 32768

def weightSlice (W i j : ℕ) : ℕ := clip (j-i) (W/B^(i+1))*B^(i+1)

theorem lane_div_shift (W a i : ℕ) : lane (W/B^a) i=lane W (a+i) := by
  unfold lane
  rw [Nat.div_div_eq_div_mul,←Nat.pow_add]

theorem weightSlice_read {W i j l : ℕ} (hl : l ≤ j) :
    lane (weightSlice W i j) l=if i<l then lane W l else 0 := by
  unfold weightSlice
  rw [lane_shift_word]
  by_cases h : i<l
  · rw [if_pos (by omega : i+1 ≤ l),if_pos h,lane_clip (by omega),lane_div_shift]
    rw [show i+1+(l-(i+1))=l by omega]
  · rw [if_neg (by omega : ¬i+1 ≤ l),if_neg h]

theorem weightSlice_lt {W i j : ℕ} (h : i ≤ j) : weightSlice W i j < B^(j+1) := by
  unfold weightSlice
  have ht := Nat.mul_lt_mul_of_pos_right (clip_lt (j-i) (W/B^(i+1))) (bn (i+1))
  rw [←Nat.pow_add,show j-i+(i+1)=j+1 by omega] at ht
  exact ht

theorem lane_single_digit {w a i : ℕ} (hw : w<B) : lane (w*B^a) i=if i=a then w else 0 := by
  rw [lane_shift_word]
  by_cases h : a ≤ i
  · rw [if_pos h]
    by_cases hi : i=a
    · subst i
      rw [Nat.sub_self,lane_zero,Nat.mod_eq_of_lt hw,if_pos rfl]
    · rw [if_neg hi]
      have he : 1 ≤ i-a := by omega
      have hh : B ≤ B^(i-a) := by
        simpa using Nat.pow_le_pow_right (by have := bp; omega : 0<B) he
      unfold lane
      rw [Nat.div_eq_of_lt (hw.trans_le hh),Nat.zero_mod]
  · rw [if_neg h,if_neg (by omega : i≠a)]

theorem lane_weight_sum {ι : Type*} (s : Finset ι) (w sh : ι→ℕ) {i M : ℕ}
    (hm : (∑ q∈s,w q) ≤ M) (hM : M<B) :
    lane (∑ q∈s,w q*B^(sh q)) i=∑ q∈s,if i=sh q then w q else 0 := by
  have hw (q : ι) (hq : q∈s) : w q<B := ((single_le_sum (fun q _=>Nat.zero_le (w q)) hq).trans hm).trans_lt hM
  have hsum (j : ℕ) (hj : j ≤ i) : (∑ q∈s,lane (w q*B^(sh q)) j)<B := by
    refine ((sum_le_sum fun q hq => ?_).trans hm).trans_lt hM
    rw [lane_single_digit (hw q hq)]
    split <;> omega
  rw [lane_sum_bounded s _ i hsum]
  exact sum_congr rfl fun q hq => lane_single_digit (hw q hq)

theorem weight_sum_lt {ι : Type*} (s : Finset ι) (w sh : ι→ℕ) {top M : ℕ}
    (hm : (∑ q∈s,w q) ≤ M) (hM : M<B) (hsh : ∀ q∈s,sh q ≤ top) :
    (∑ q∈s,w q*B^(sh q))<B^(top+1) := by
  calc
    _ ≤ ∑ q∈s,w q*B^top := sum_le_sum fun q hq => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := bp; omega) (hsh q hq))
    _ = (∑ q∈s,w q)*B^top := by rw [sum_mul]
    _ ≤ M*B^top := Nat.mul_le_mul_right _ hm
    _ < B^(top+1) := by rw [Nat.pow_succ,Nat.mul_comm (B^top) B]; exact Nat.mul_lt_mul_of_pos_right hM (bn top)

theorem packed_weight_eq {ι : Type*} (s : Finset ι) (w sh : ι→ℕ) (W top M : ℕ)
    (hm : (∑ q∈s,w q) ≤ M) (hM : M<B) (hsh : ∀ q∈s,sh q ≤ top)
    (hsize : W<B^(top+1)) (hread : ∀ i ≤ top,lane W i=∑ q∈s,if i=sh q then w q else 0) :
    W=∑ q∈s,w q*B^(sh q) := by
  have hsum := weight_sum_lt s w sh hm hM hsh
  apply Nat.le_antisymm
  · apply lanes_le hsize
    intro i hi
    rw [hread i (by omega),lane_weight_sum s w sh hm hM]
  · apply lanes_le hsum
    intro i hi
    rw [hread i (by omega),lane_weight_sum s w sh hm hM]

end Second.Early
