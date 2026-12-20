import Second.Frames.MiddleQuotientRead
import Second.Frames.MiddleTracePrefix

/-! Integer quotient blocks are selected by indices in the uniformly
verified prefix table. The default ticket is valid at zero as well. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def PrefixTicket.readAt (rs : Array PrefixTicket) (i : ℕ) := (rs[i]?).getD PrefixTicket.zero

theorem PrefixTicket.readAt_valid {rs : List PrefixTicket} (h : ∀ r∈rs,r.valid) (i : ℕ) :
    (PrefixTicket.readAt rs.toArray i).valid := by
  unfold PrefixTicket.readAt
  rw [List.getElem?_toArray]
  by_cases hi : i<rs.length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (le_of_not_gt hi),Option.getD_none]
    exact PrefixTicket.zero_valid

structure QuotientIndices where
  left : ℕ
  right : ℕ
  inner : ℕ
  deriving DecidableEq

def QuotientIndices.read (rs : Array PrefixTicket) (k : QuotientIndices) : QuotientBlock :=
  ⟨PrefixTicket.readAt rs k.left,PrefixTicket.readAt rs k.right,PrefixTicket.readAt rs k.inner⟩

theorem QuotientIndices.read_valid {rs : List PrefixTicket} (h : ∀ r∈rs,r.valid) (k : QuotientIndices) :
    (k.read rs.toArray).valid := ⟨PrefixTicket.readAt_valid h _,PrefixTicket.readAt_valid h _,PrefixTicket.readAt_valid h _⟩

def quotientIndices_read (rs : Array PrefixTicket) (is : List QuotientIndices) : List QuotientBlock :=
  is.map (QuotientIndices.read rs)

theorem quotientIndices_valid {rs : List PrefixTicket} (h : ∀ r∈rs,r.valid) (is : List QuotientIndices) :
    ∀ r∈quotientIndices_read rs.toArray is,r.valid := by
  intro r hr
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hr
  exact k.read_valid h

theorem PrefixTicket.trace_read {r : PrefixTicket} (hr : r.valid) :
    (r.read 0:ℝ)/middleScale≤columnMass (labels 15 1 r.x) colH := by
  rw [hr ⟨0,by decide⟩]
  have he : prefixValue 0 r.x=∑ n∈Icc 1 r.x,traceInt n := by simp [prefixValue,prefixTerm]
  rw [he,Nat.cast_sum,sum_div]
  exact trace_prefix_lower r.x

end
end Second.Frames
