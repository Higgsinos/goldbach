import Second.Frames.MiddleMomentProduct
import Second.Frames.MiddleTripleInteger
import Second.Frames.MiddlePrefixCert

/-! Integer quotient blocks are disjoint consecutive intervals. Their
three prefix tickets suffice for the degree-two positive triple sum. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

structure QuotientBlock where
  left : PrefixTicket
  right : PrefixTicket
  inner : PrefixTicket

def QuotientBlock.good (U : ℕ) (r : QuotientBlock) : Prop :=
  r.left.x<r.right.x ∧ r.right.x≤U ∧ r.inner.x=U/(r.left.x+1) ∧ r.inner.x=U/r.right.x
instance (U : ℕ) (r : QuotientBlock) : Decidable (r.good U) := by unfold QuotientBlock.good; infer_instance

theorem QuotientBlock.const_quotient {U : ℕ} {r : QuotientBlock} (hr : r.good U) {g : ℕ}
    (hg : g∈Ioc r.left.x r.right.x) : U/g=r.inner.x := by
  obtain ⟨h1,h2,h3,h4⟩:=hr
  obtain ⟨hl,hh⟩:=mem_Ioc.mp hg
  have hupper : U/g≤U/(r.left.x+1) := Nat.div_le_div_left (by omega) (by omega)
  have hlower : U/r.right.x≤U/g := Nat.div_le_div_left hh (by omega)
  omega

def quotientSlice (omit7 : Bool) (U : ℕ) (r : QuotientBlock) : Finset ℕ :=
  (middleRange omit7 U).filter (fun n=>r.left.x<n ∧ n≤r.right.x)

def quotientTriple (W : ℕ→ℝ) (omit7 : Bool) (U i : ℕ) : ℝ :=
  ∑ g∈middleRange omit7 U,∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),
    W g*W j*W k*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i

theorem QuotientBlock.triple_eq {U : ℕ} {r : QuotientBlock} (hr : r.good U) (omit7 : Bool) (W : ℕ→ℝ) (i : ℕ) :
    (∑ g∈quotientSlice omit7 U r, ∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),
      W g*W j*W k*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i)=
    tripleMoment W (quotientSlice omit7 U r) (middleRange omit7 r.inner.x) i := by
  unfold tripleMoment
  apply sum_congr rfl
  intro g hg
  have h := mem_filter.mp hg
  rw [r.const_quotient hr (mem_Ioc.mpr h.2)]

def blocksCover (U start : ℕ) : List QuotientBlock→Prop
  | []=>start=U
  | r::rs=>r.left.x=start ∧ r.good U ∧ blocksCover U r.right.x rs
instance (U start : ℕ) (rs : List QuotientBlock) : Decidable (blocksCover U start rs) := by
  induction rs generalizing start with
  | nil => unfold blocksCover; infer_instance
  | cons r rs ih => unfold blocksCover; letI:=ih r.right.x; infer_instance

theorem quotient_group_sum {U start : ℕ} {rs : List QuotientBlock} (hr : blocksCover U start rs)
    (omit7 : Bool) (F : ℕ→ℝ) :
    (∑ g∈(middleRange omit7 U).filter (fun n=>start<n),F g)=
      (rs.map (fun r=>∑ g∈quotientSlice omit7 U r,F g)).sum := by
  induction rs generalizing start with
  | nil =>
    simp only [blocksCover] at hr
    subst start
    have h : (middleRange omit7 U).filter (fun n=>U<n)=∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      have h1 :=(mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
      exact (not_lt_of_ge h1) (mem_filter.mp hn).2
    simp [h]
  | cons r rs ih =>
    obtain ⟨hleft,hgood,htail⟩:=hr
    have hsplit:=sum_filter_add_sum_filter_not ((middleRange omit7 U).filter (fun n=>start<n)) (fun n=>n≤r.right.x) F
    have h1 : ((middleRange omit7 U).filter (fun n=>start<n)).filter (fun n=>n≤r.right.x)=quotientSlice omit7 U r := by
      ext n; simp [hleft,quotientSlice,and_assoc]
    have h2 : ((middleRange omit7 U).filter (fun n=>start<n)).filter (fun n=>¬n≤r.right.x)=
      (middleRange omit7 U).filter (fun n=>r.right.x<n) := by
      have h := hgood.1
      rw [hleft] at h
      ext n
      simp only [mem_filter,not_le]
      constructor
      · rintro ⟨⟨hn,_⟩,he⟩; exact ⟨hn,he⟩
      · rintro ⟨hn,he⟩; exact ⟨⟨hn,h.trans he⟩,he⟩
    rw [h1,h2,ih htail] at hsplit
    simpa using hsplit.symm

theorem quotientTriple_groups {U : ℕ} {rs : List QuotientBlock} (hr : blocksCover U 0 rs)
    (omit7 : Bool) (W : ℕ→ℝ) (i : ℕ) :
    quotientTriple W omit7 U i=(rs.map (fun r=>tripleMoment W (quotientSlice omit7 U r) (middleRange omit7 r.inner.x) i)).sum := by
  have h :=quotient_group_sum hr omit7 (fun g=>∑ j∈middleRange omit7 (U/g),∑ k∈middleRange omit7 (U/g),
    W g*W j*W k*(log (g:ℝ)+log (j:ℝ)+log (k:ℝ))^i)
  have hh : (middleRange omit7 U).filter (fun n=>0<n)=middleRange omit7 U := by
    ext n; simp only [mem_filter,and_iff_left_iff_imp]
    intro hn
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [hh] at h
  unfold quotientTriple
  refine h.trans ?_
  have hgood : ∀ r∈rs,r.good U := by
    clear h
    generalize 0=start at hr
    induction rs generalizing start with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨h1,h2,h3⟩:=hr
      intro r hr'
      exact (List.mem_cons.mp hr').elim (fun he=>he.symm▸h2) (ih t.right.x h3 r)
  congr 1
  apply List.map_congr_left
  intro r hr'
  exact r.triple_eq (hgood r hr') omit7 W i

end
end Second.Frames


