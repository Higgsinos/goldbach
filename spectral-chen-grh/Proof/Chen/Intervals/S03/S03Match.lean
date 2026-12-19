import Chen.Intervals.S03.S03Check
import Chen.Estimates.Early.ReciprocalHighRows
import SpectralChen.Transfer.GlobalResolventMicroRateData

/-! Every logarithmic cell has a certified source for its reflection
coefficient. The endpoints and the two cutoffs must agree verbatim. -/
namespace SignedReflection.Reciprocal.Micro
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Micro (current)
open SpectralChen.Resolvent.Finite.Micro (coeffCheck)
local notation "Upper" => SpectralChen.Intervals.Rows.Ordered.Lower.Row
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
set_option Elab.async false

def intervalChain (a : ℕ) : List Row → Bool
  | [] => decide (16912 ≤ a)
  | r::rs => decide (a = r.lo ∧ a < r.hi) && intervalChain r.hi rs

theorem ordered : intervalChain 8400 testRows = true := by decide +kernel
theorem intervalChain_cover {L : ℝ} (h' : L < 42.28) (rs : List Row) (a : ℕ)
    (h : (a:ℝ)/400 ≤ L) (hc : intervalChain a rs = true) :
    ∃ r ∈ rs, r.lo/400 ≤ L ∧ L ≤ r.hi/400 := by
  induction rs generalizing a with
  | nil =>
    have hb : 16912 ≤ a := of_decide_eq_true hc
    have hh : (16912:ℝ) ≤ a := by exact_mod_cast hb
    linarith
  | cons r rs ih =>
    rw [intervalChain,Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := of_decide_eq_true hc.1
    rcases le_total L ((r.hi:ℝ)/400) with hl|hl
    · exact ⟨r,List.mem_cons_self,ha ▸ h,hl⟩
    obtain ⟨s,hs,hl,hu⟩ := ih r.hi hl hc.2
    exact ⟨s,List.mem_cons_of_mem _ hs,hl,hu⟩


theorem span {x : ℝ} (ha : 21 ≤ x) (hb : x < 42.28) :
    ∃ r ∈ testRows, r.lo/400 ≤ x ∧ x ≤ r.hi/400 :=
  intervalChain_cover hb testRows 8400 (by push_cast; linarith) ordered

def packet (p : Upper) := SpectralChen.Resolvent.Finite.Micro.reflected p (highM p)
def alignedPrice (p : Upper) (k : ℕ) := highM p*(S+fetch (packet p).initial.u k)
def accepts (r : Row) (p : Upper) : Bool :=
  r.lo == p.lo && r.hi == p.hi && r.iz == p.iz && r.iy == p.iy &&
  coeffCheck p && (packet p).check &&
  decide (S ≤ 8*highM p ∧ r.k < (packet p).n ∧ 100*S^2 + 10^10*alignedPrice p r.k ≤ r.m*S^2)
def booked (r : Row) : Bool :=
  if r.lo < 11650 then rows.contains r else current.any (accepts r)

theorem booked0 : sheet0.all booked = true := by decide +kernel
theorem booked1 : sheet1.all booked = true := by decide +kernel
theorem booked2 : sheet2.all booked = true := by decide +kernel
theorem booked3 : sheet3.all booked = true := by decide +kernel
theorem booked4 : sheet4.all booked = true := by decide +kernel
theorem booked5 : sheet5.all booked = true := by decide +kernel
theorem booked6 : sheet6.all booked = true := by decide +kernel
theorem booked7 : sheet7.all booked = true := by decide +kernel
theorem booked8 : sheet8.all booked = true := by decide +kernel
theorem booked9 : sheet9.all booked = true := by decide +kernel
theorem booked10 : sheet10.all booked = true := by decide +kernel
theorem booked11 : sheet11.all booked = true := by decide +kernel
theorem booked12 : sheet12.all booked = true := by decide +kernel
theorem booked13 : sheet13.all booked = true := by decide +kernel
theorem booked14 : sheet14.all booked = true := by decide +kernel

theorem testRows_booked : testRows.all booked = true := by
  simp only [testRows,List.all_append,Bool.true_and,booked0,booked1,booked2,booked3,booked4,booked5,booked6,booked7,booked8,booked9,booked10,booked11,booked12,booked13,booked14]

theorem lookup {r : Row} (hr : r ∈ testRows) :
    r ∈ rows ∨ ∃ p ∈ current, accepts r p = true := by
  have hh := List.all_eq_true.mp testRows_booked r hr
  unfold booked at hh
  split at hh
  · left; simpa using hh
  exact Or.inr (List.any_eq_true.mp hh)

#print axioms lookup
#print axioms span
end SignedReflection.Reciprocal.Micro
