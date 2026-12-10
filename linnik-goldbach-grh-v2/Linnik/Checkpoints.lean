import Std
import Linnik.CellTable

/-!
# Numerical checkpoints

The imported table contains the outward-rounded cell budgets printed by
`verify_linnik.py` (K = 18 and K = 17) and `verify_linnik12.py` (K = 12).
A finite row takes the maximum over its cells. The tail row records the
uniform bound. This file checks the row budgets and dyadic slab cover.
-/

namespace Linnik.Checkpoints

inductive Family where
  | secondMoment18
  | direct17
  | direct12
  deriving DecidableEq

structure Row where
  slab : Nat
  budgetMillionths : Nat
  deriving DecidableEq

def budgetDenominator : Nat := 1_000_000

/-- Exact interpretation of a printed six-place decimal. -/
def Row.budget (row : Row) : Rat :=
  (row.budgetMillionths : Rat) / (budgetDenominator : Rat)

def firstSlab : Family → Nat
  | .secondMoment18 => 76
  | .direct17 => 75
  | .direct12 => 71

def tailStart : Nat := 120

private def cellTable : Family → List (List Nat)
  | .secondMoment18 => cells18
  | .direct17 => cells17
  | .direct12 => cells12

def finiteCells (family : Family) (slab : Nat) : List Nat :=
  (cellTable family).getD (slab - firstSlab family) []

def finiteRows (family : Family) : List Row :=
  (cellTable family).mapIdx fun index cells =>
    ⟨firstSlab family + index, cells.foldl max 0⟩

def tailRow : Family → Row
  | .secondMoment18 => ⟨120, tail18⟩
  | .direct17 => ⟨120, tail17⟩
  | .direct12 => ⟨120, tail12⟩

/-- The peak row reported in each verifier's summary. -/
def peakRow : Family → Row
  | .secondMoment18 => ⟨peak18.1, peak18.2⟩
  | .direct17 => ⟨peak17.1, peak17.2⟩
  | .direct12 => ⟨peak12.1, peak12.2⟩

/-- Every expected finite index occurs once, in order. -/
theorem finite_indices (family : Family) :
    (finiteRows family).map Row.slab =
      List.range' (firstSlab family) (tailStart - firstSlab family) := by
  cases family <;> decide

theorem tail_anchor (family : Family) : (tailRow family).slab = tailStart := by
  cases family <;> rfl

theorem peak_present (family : Family) : peakRow family ∈ finiteRows family := by
  cases family <;> decide

theorem finite_row_le_peak (family : Family) (row : Row) (h : row ∈ finiteRows family) :
    row.budgetMillionths ≤ (peakRow family).budgetMillionths := by
  have checked : (finiteRows family).all
      (fun row => decide (row.budgetMillionths ≤ (peakRow family).budgetMillionths)) = true := by
    cases family <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp checked row h)

theorem tail_row_le_peak (family : Family) :
    (tailRow family).budgetMillionths ≤ (peakRow family).budgetMillionths := by
  cases family <;> decide

theorem peak_lt_one (family : Family) :
    (peakRow family).budgetMillionths < budgetDenominator := by
  cases family <;> decide

theorem budget_lt_one_iff (row : Row) :
    row.budget < 1 ↔ row.budgetMillionths < budgetDenominator := by
  have hDen : 0 < (budgetDenominator : Rat) := by decide
  rw [Row.budget, Rat.div_lt_iff hDen, Rat.one_mul, Rat.natCast_lt_natCast]

theorem finite_budget_lt_one (family : Family) (row : Row) (h : row ∈ finiteRows family) :
    row.budget < 1 :=
  (budget_lt_one_iff row).mpr (Nat.lt_of_le_of_lt (finite_row_le_peak family row h)
    (peak_lt_one family))

theorem tail_budget_lt_one (family : Family) : (tailRow family).budget < 1 :=
  (budget_lt_one_iff _).mpr (Nat.lt_of_le_of_lt (tail_row_le_peak family) (peak_lt_one family))

theorem finite_slab_present (family : Family) {slab : Nat}
    (hFirst : firstSlab family ≤ slab) (hTail : slab < tailStart) :
    ∃ row ∈ finiteRows family, row.slab = slab := by
  apply List.mem_map.mp
  rw [finite_indices, List.mem_range'_1]
  exact ⟨hFirst, by omega⟩

/-- Each index from the first slab onward has a recorded budget below one. -/
theorem slab_cover (family : Family) {slab : Nat} (hFirst : firstSlab family ≤ slab) :
    (∃ row ∈ finiteRows family, row.slab = slab ∧ row.budget < 1) ∨
      ((tailRow family).slab ≤ slab ∧ (tailRow family).budget < 1) := by
  by_cases h : slab < tailStart
  · obtain ⟨row, hRow, hSlab⟩ := finite_slab_present family hFirst h
    exact Or.inl ⟨row, hRow, hSlab, finite_budget_lt_one family row hRow⟩
  · rw [tail_anchor]
    exact Or.inr ⟨Nat.le_of_not_gt h, tail_budget_lt_one family⟩

/-- Multiplier on `N` when clearing the denominator of `N/8` or `101*N/800`. -/
def scaleNumerator : Family → Nat
  | .direct12 => 101
  | _ => 1

/-- Multiplier on the dyadic endpoints when clearing that denominator. -/
def scaleDenominator : Family → Nat
  | .direct12 => 800
  | _ => 8

def boundary (family : Family) (slab : Nat) : Nat :=
  2 ^ slab * scaleDenominator family

/--
The half-open dyadic slabs and the uniform tail cover the whole range
from the first slab onward. Any initial high-range restriction on `N`
can be imposed separately.
-/
theorem interval_cover (family : Family) (N : Nat)
    (hFirst : boundary family (firstSlab family) ≤ scaleNumerator family * N) :
    (∃ row ∈ finiteRows family, boundary family row.slab ≤ scaleNumerator family * N ∧
      scaleNumerator family * N < boundary family (row.slab + 1) ∧ row.budget < 1) ∨
    (boundary family (tailRow family).slab ≤ scaleNumerator family * N ∧
      (tailRow family).budget < 1) := by
  have hDen : 0 < scaleDenominator family := by cases family <;> decide
  let scaled := (scaleNumerator family * N) / scaleDenominator family
  have hPow : 2 ^ firstSlab family ≤ scaled := (Nat.le_div_iff_mul_le hDen).mpr hFirst
  have hNonzero : scaled ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hPow)
  have hIndex : firstSlab family ≤ scaled.log2 := (Nat.le_log2 hNonzero).mpr hPow
  have hLower : boundary family scaled.log2 ≤ scaleNumerator family * N :=
    (Nat.le_div_iff_mul_le hDen).mp (Nat.log2_self_le hNonzero)
  have hUpper : scaleNumerator family * N < boundary family (scaled.log2 + 1) :=
    (Nat.div_lt_iff_lt_mul hDen).mp Nat.lt_log2_self
  rcases slab_cover family hIndex with ⟨row, hRow, hSlab, hBudget⟩ | ⟨hSlab, hBudget⟩
  · exact Or.inl ⟨row, hRow, hSlab.symm ▸ hLower, hSlab.symm ▸ hUpper, hBudget⟩
  · have hBoundary : boundary family (tailRow family).slab ≤ boundary family scaled.log2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSlab)
    exact Or.inr ⟨Nat.le_trans hBoundary hLower, hBudget⟩

end Linnik.Checkpoints
