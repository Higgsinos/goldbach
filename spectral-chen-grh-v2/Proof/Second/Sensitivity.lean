import Second.TransferAblation
import Second.Flow.HighPairs

/-! Match the two responses to the ordinary and reflected data used in
the proof, retaining the actual endpoint fees. -/
namespace Second.Flow.Compact.ResponseTest
open Second.Frames.CompactPrincipal (NumericRow)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def actual : NumericRow × CellData :=
  (⟨31296,31360,2912,10560,45700665,11478900,3343741131,194579489249,
    205613321,1107317037931815,5672130803486643⟩,
   ⟨15616,15680,1456,5280,132,32,8,364,1952,640,1320,527,
    3680907583610,2267367405352211,5095348837681193,100,100,
    11783292167473387047860837174326,32053941942817223342492085602397,2,0⟩)

theorem actual_mem : actual ∈ highPairs := by decide +kernel

/-- Replace exactly the two ordinary outputs that enter the sign test.
The reflected row, all cell geometry and all other charges are fixed. -/
def replace (P : BlockGrid) : NumericRow × CellData :=
  (actual.1, { actual.2 with
    neg := packedPriceAt P 32 8 true 1952 + 100
    tagY := packedTagNum P 32 8 1952 364 1320 + 10^19 })

theorem measured_is_actual : replace (response true) = actual := by
  rw [measured_response]
  decide +kernel

theorem gap_iff (P : BlockGrid) : highGap (replace P) ↔ charge P < limit := by
  rfl

/-- The sign is reversed by dropping the conductor contraction at ticks
250 through 364 and at the final partial tick of the same row. -/
theorem contraction_changes_sign :
    actual ∈ highPairs ∧ highGap actual ∧ ¬ highGap (replace (response false)) := by
  obtain ⟨hp,hn⟩ := opposite_signs
  refine ⟨actual_mem,?_,?_⟩
  · rw [← measured_is_actual, gap_iff]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hp
  · rw [gap_iff]
    exact not_lt_of_ge (le_trans (Nat.le_add_right _ _) hn.le)

#print axioms contraction_changes_sign
end Second.Flow.Compact.ResponseTest
