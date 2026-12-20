import Second.Frames.MiddleQuotientPrefix
import Second.Frames.MiddleQuotientPolynomial

/-! The three logarithmic moments are evaluated by a fixed homogeneous
polynomial. All upper comparisons precede the common scale conversion. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 800000

theorem QuotientBlock.price_read {r : QuotientBlock} {U i : ℕ} (hr : r.valid) (hg : r.good U) (hi : i≤2) (half omit7 : Bool) :
    tripleMoment (midRealWeight half) (quotientSlice omit7 U r) (middleRange omit7 r.inner.x) i≤(r.price half omit7 i:ℝ)/(middleScale:ℝ)^3 := by
  let s:=quotientSlice omit7 U r
  let t:=middleRange omit7 r.inner.x
  let W:=midRealWeight half
  let A (i : ℕ):ℝ:=blockMoment W s i
  let B (i : ℕ):ℝ:=blockMoment W t i
  let a (i : ℕ):ℝ:=(r.outerMoment half omit7 i:ℝ)
  let b (i : ℕ):ℝ:=(r.inner.moment half omit7 i:ℝ)
  let S:ℝ:=middleScale
  have ha (i : ℕ) (hi : i≤2) : A i≤a i/S := r.outer_read hr hg hi half omit7
  have hb (i : ℕ) (hi : i≤2) : B i≤b i/S := r.inner_read hr hi half omit7
  have ha0 (i : ℕ) : 0≤A i := blockMoment_nonneg half s i
  have hb0 (i : ℕ) : 0≤B i := blockMoment_nonneg half t i
  have hform : tripleMoment W s t i=triplePolynomial (A 0) (A 1) (A 2) (B 0) (B 1) (B 2) i := by
    interval_cases i
    · exact tripleMoment_zero W s t
    · exact tripleMoment_one W s t
    · exact tripleMoment_two W s t
  have hpoly :=triplePolynomial_mono hi (ha 0 (by decide)) (ha 1 (by decide)) (ha 2 (by decide))
      (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) (ha0 0) (ha0 1) (ha0 2) (hb0 0) (hb0 1) (hb0 2)
  have hcast : triplePolynomial (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) i=(r.price half omit7 i:ℝ) := by
    interval_cases i <;> simp only [triplePolynomial,QuotientBlock.price,ite_true,ite_false,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide] <;>
      unfold a b <;> push_cast <;> ring
  change tripleMoment W s t i≤(r.price half omit7 i:ℝ)/S^3
  rw [hform,←hcast]
  rw [←triplePolynomial_scale (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) S hi]
  exact hpoly

def quotientPrice (rs : List QuotientBlock) (half omit7 : Bool) (i : ℕ) : ℕ :=
  (rs.map fun r=>r.price half omit7 i).sum

theorem blocksCover_good {U l : ℕ} {rs : List QuotientBlock} (hr : blocksCover U l rs) : ∀ r∈rs,r.good U := by
  induction rs generalizing l with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨_,h,ht⟩:=hr
    intro r hr
    rcases List.mem_cons.mp hr with he|hm
    · simpa [he] using h
    · exact ih ht r hm

theorem list_map_sum_le {α : Type*} (rs : List α) (f g : α→ℝ) (h : ∀ r∈rs,f r≤g r) :
    (rs.map f).sum≤(rs.map g).sum := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun r hr=>h r (by simp [hr]))

theorem quotientTriple_price {U i : ℕ} {rs : List QuotientBlock} (hr : blocksCover U 0 rs)
    (hv : ∀ r∈rs,r.valid) (hi : i≤2) (half omit7 : Bool) :
    quotientTriple (midRealWeight half) omit7 U i≤(quotientPrice rs half omit7 i:ℝ)/(middleScale:ℝ)^3 := by
  rw [quotientTriple_groups hr]
  have hh:=list_map_sum_le rs
    (fun r=>tripleMoment (midRealWeight half) (quotientSlice omit7 U r) (middleRange omit7 r.inner.x) i)
    (fun r=>(r.price half omit7 i:ℝ)/(middleScale:ℝ)^3)
    (fun r h=>r.price_read (hv r h) (blocksCover_good hr r h) hi half omit7)
  refine hh.trans_eq ?_
  clear hr hv hh
  unfold quotientPrice
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [ih]
end
end Second.Frames


