import Second.Flow.PackedDot

namespace Second.Flow.Compact
open Finset SpectralChen.Lanes
open scoped Classical

/-- A general carry-free weighted dot product between a packed price
word and shifted nonnegative scalar weights. The mass bound is the sum
of the weights, so there is no restriction on how they share a lane. -/
theorem lane_weighted_dot {ι : Type*} (X : ℕ) (s : Finset ι) (w shift : ι→ℕ)
    (top A M : ℕ) (hc : ∀ j ≤ top,lane X j ≤ A) (hm : (∑ q∈s,w q) ≤ M) (hB : A*M < B)
    (hs : ∀ q∈s,shift q ≤ top) :
    lane (X*(∑ q∈s,w q*B^(shift q))) top=∑ q∈s,w q*lane X (top-shift q) := by
  have hw : ∀ q∈s,w q ≤ M := fun q hq=>(single_le_sum (fun q _=>Nat.zero_le (w q)) hq).trans hm
  have hmul : ∀ q∈s, ∀ j ≤ top,lane X j*w q < B := by
    intro q hq j hj
    exact (Nat.mul_le_mul (hc j hj) (hw q hq)).trans_lt hB
  have hterm : ∀ q∈s,∀ j ≤ top,
      lane (X*(w q*B^(shift q))) j = if shift q ≤ j then lane X (j-shift q)*w q else 0 := by
    intro q hq j hj
    rw [←Nat.mul_assoc,lane_shift_word]
    split
    next h => rw [lane_mul (by omega : j-shift q < top+1) (fun l hl=>hmul q hq l (by omega))]
    next=>rfl
  have hsum : ∀ j ≤ top,(∑ q∈s,lane (X*(w q*B^(shift q))) j) < B := by
    intro j hj
    calc
      _  ≤  ∑ q∈s,A*w q := by
        apply sum_le_sum
        intro q hq
        rw [hterm q hq j hj]; split
        · exact Nat.mul_le_mul_right _ (hc _ (by omega))
        · exact Nat.zero_le _
      _ = A*(∑ q∈s,w q) := by rw [mul_sum]
      _  ≤  A*M := Nat.mul_le_mul_left _ hm
      _ < B := hB
  rw [mul_sum,lane_sum_bounded s _ top hsum]
  apply sum_congr rfl
  intro q hq
  rw [hterm q hq top le_rfl,if_pos (hs q hq),Nat.mul_comm]

end Second.Flow.Compact

