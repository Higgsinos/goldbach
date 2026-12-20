import Mathlib

namespace SignedReflection.Reciprocal.Micro

def score (N : ℕ) : ℕ :=
  (if N%3 = 0 then 2 else 1) * (if N%5 = 0 then 4 else 3) * (if N%7 = 0 then 6 else 5)
def pass (N t : ℕ) : Bool := decide (N%3 ≠ t%3 ∧ N%5 ≠ t%5 ∧ N%7 ≠ t%7)

lemma score_range (N : ℕ) : 15 ≤ score N ∧ score N ≤ 48 := by
  unfold score
  split_ifs <;> decide

end SignedReflection.Reciprocal.Micro
