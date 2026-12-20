import Second.Frames.MiddleQuotient

/-! Read each finite quotient block from its checked integer prefixes.
The positive mixed moments are rounded before addition, so no lower
estimate is introduced by a prefix difference. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 600000

def prefixIndex (half omit7 : Bool) (i : ℕ) : ℕ := 1+(if omit7 then 6 else 0)+(if half then 3 else 0)+i

theorem prefixIndex_lt (half omit7 : Bool) {i : ℕ} (hi : i≤2) : prefixIndex half omit7 i<13 := by cases half <;> cases omit7 <;> simp [prefixIndex] <;> omega

theorem prefixIndex_value (half omit7 : Bool) {i x : ℕ} (hi : i≤2) :
    prefixValue (prefixIndex half omit7 i) x=midPrefix half omit7 i middleLog x := by
  unfold prefixValue midPrefix
  apply sum_congr rfl
  intro n hn
  unfold prefixTerm
  cases half <;> cases omit7 <;> interval_cases i <;> rfl

def PrefixTicket.moment (r : PrefixTicket) (half omit7 : Bool) (i : ℕ) := r.read (prefixIndex half omit7 i)

theorem PrefixTicket.moment_read {r : PrefixTicket} (hr : r.valid) (half omit7 : Bool) {i : ℕ} (hi : i≤2) :
    r.moment half omit7 i=midPrefix half omit7 i middleLog r.x := by
  unfold PrefixTicket.moment
  exact (hr ⟨prefixIndex half omit7 i,prefixIndex_lt half omit7 hi⟩).trans (prefixIndex_value half omit7 hi)


end
end Second.Frames
