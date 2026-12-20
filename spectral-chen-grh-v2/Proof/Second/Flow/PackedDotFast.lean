import Second.Flow.PackedDot

namespace Second.Flow.Compact
open Finset SpectralChen.Lanes

/-- The packed word of tag weights can be produced with shifts, avoiding
repeated exponentiation and multiplication by a power of the lane base. -/
def tagMassWordFast (K k i z e : ℕ) : ℕ :=
  ∑ q∈Ioc z e,tagWeight K e q <<< (width*(i*k/K-(i-q)*k/K))

lemma tagMassWordFast_eq (K k i z e : ℕ) : tagMassWordFast K k i z e=tagMassWord K k i z e := by
  unfold tagMassWordFast tagMassWord
  apply sum_congr rfl
  intro q hq
  rw [Nat.shiftLeft_eq,Nat.pow_mul]
  rfl

/-- Fetching the coefficient of the product is the corresponding
shift-and-mask operation. -/
def dotFetch (x i : ℕ) : ℕ := (x >>> (width*i)) &&& (B-1)

lemma dotFetch_lane (x i : ℕ) : dotFetch x i=lane x i := by
  rw [dotFetch,B,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

end Second.Flow.Compact

