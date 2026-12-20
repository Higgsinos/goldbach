import Second.Frames.CompactPrincipal256

/-! The compact subcells are obtained by bisecting the prescribed lower
part of the original endpoint list. Every endpoint is stored in units
1/256; the unchanged short and long cutoffs are doubled exactly. -/
namespace Second.Frames.CompactPrincipal
open Real Finset
open SignedReflection.Reciprocal

structure Subcell where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  parent : S09.Row
  deriving DecidableEq

def children (r : S09.Row) : List Subcell :=
  if r.lo<502*128 then
    [⟨2*r.lo,r.lo+r.hi,2*r.iz,2*r.iy,r⟩,⟨r.lo+r.hi,2*r.hi,2*r.iz,2*r.iy,r⟩]
  else [⟨2*r.lo,2*r.hi,2*r.iz,2*r.iy,r⟩]

def cells : List Subcell := S09.rows.flatMap children

def Subcell.good (r : Subcell) : Prop :=
  27136≤r.hi ∧ 2528≤r.iz ∧ 9170≤r.iy ∧ 2*r.iz+2*r.iy≤r.hi ∧ r.hi+12≤r.iz+3*r.iy ∧
  r.lo<r.hi ∧ 20*r.hi≤21*r.lo ∧ 10*r.iz≤r.lo ∧ 3*r.hi≤10*r.iy ∧ 2*r.iy≤r.lo ∧ r.hi≤12*r.iz

instance (r : Subcell) : Decidable r.good := by unfold Subcell.good; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem cells_checked : cells.length=1283 ∧ cells.all (fun r=>decide r.good)=true := by decide +kernel

theorem cells_good {r : Subcell} (hr : r∈cells) : r.good :=
  of_decide_eq_true (List.all_eq_true.mp cells_checked.2 r hr)

theorem cells_geometry {r : Subcell} (hr : r∈cells) : Geometry r.hi r.iz r.iy := by
  rcases cells_good hr with ⟨h₁,h₂,h₃,h₄,h₅,_⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem subcell_cover {L : ℝ} (hL : 106≤L) (hL' : L≤4600) :
    ∃ r∈cells,(r.lo:ℝ)/256≤L ∧ L≤(r.hi:ℝ)/256 ∧ r.parent∈S09.rows := by
  obtain ⟨s,hs,ha,hb⟩:=S09.cover hL hL'
  by_cases hsplit : s.lo<502*128
  · rcases le_total L (((s.lo+s.hi:ℕ):ℝ)/256) with h|h
    · let r : Subcell:=⟨2*s.lo,s.lo+s.hi,2*s.iz,2*s.iy,s⟩
      have hr : r∈children s := by simp [children,hsplit,r]
      refine ⟨r,List.mem_flatMap.mpr ⟨s,hs,hr⟩,?_,h,hs⟩
      dsimp [r]
      push_cast
      linarith
    · let r : Subcell:=⟨s.lo+s.hi,2*s.hi,2*s.iz,2*s.iy,s⟩
      have hr : r∈children s := by simp [children,hsplit,r]
      refine ⟨r,List.mem_flatMap.mpr ⟨s,hs,hr⟩,h,?_,hs⟩
      dsimp [r]
      push_cast
      linarith
  · let r : Subcell:=⟨2*s.lo,2*s.hi,2*s.iz,2*s.iy,s⟩
    have hr : r∈children s := by simp [children,hsplit,r]
    refine ⟨r,List.mem_flatMap.mpr ⟨s,hs,hr⟩,?_,?_,hs⟩ <;> dsimp [r] <;> push_cast <;> linarith

def Subcell.principal (r : Subcell) := M r.hi r.iz r.iy
def Subcell.sigma (r : Subcell) := S r.hi r.iz r.iy

end Second.Frames.CompactPrincipal
