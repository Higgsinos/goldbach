import Second.Flow.CellTable
import Second.Flow.CompactCompute
import Second.Frames.CompactNumericCertificate

namespace Second.Flow.Compact
open Second.Frames.CompactPrincipal (NumericRow numericRows)

/-- Merge the sorted reflected subcells against the ordinary mother cells. -/
def alignHigh : List NumericRow → List CellData → List (NumericRow × CellData)
  | [],_ => []
  | r::rs, cs =>
    match cs.dropWhile (fun c=>2*c.hi  ≤  r.lo) with
    | [] => []
    | c::ds => (r,c)::alignHigh rs (c::ds)

lemma alignHigh_mem {R : List NumericRow} {C : List CellData} {p : NumericRow × CellData}
    (hp : p∈alignHigh R C) : p.1∈R  ∧  p.2∈C := by
  induction R generalizing C with
  | nil => simp [alignHigh] at hp
  | cons r R ih =>
    simp only [alignHigh] at hp
    split at hp
    next a h => simp at hp
    next a c cs h =>
      have hsub : c::cs⊆C := by
        rw [←h]
        exact List.dropWhile_subset _
      simp only [List.mem_cons] at hp
      rcases hp with rfl|hp
      · exact ⟨by simp,hsub (by simp)⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1,hsub (ih hp).2⟩

def highPairs := alignHigh numericRows cells

def highContinuous (a b : ℕ) : List (NumericRow × CellData) → Bool
  | [] => decide (a=b)
  | (r,_)::rs => decide (a=r.lo  ∧  a < r.hi) && highContinuous r.hi b rs

lemma highContinuous_cover {a b : ℕ} {ps : List (NumericRow × CellData)}
    (h : highContinuous a b ps=true) {x : ℝ} (hl : (a:ℝ)  ≤  x) (hr : x < b) :
    ∃ p∈ps,(p.1.lo:ℝ)  ≤  x  ∧  x < p.1.hi := by
  induction ps generalizing a with
  | nil => have he : a=b := of_decide_eq_true h; subst b; linarith
  | cons p ps ih =>
    obtain ⟨r,c⟩ := p
    simp only [highContinuous,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hx : x < r.hi
    · exact ⟨(r,c),by simp,by simpa [h.1.1] using hl,hx⟩
    · obtain ⟨p,hp,hp'⟩ := ih h.2 (le_of_not_gt hx)
      exact ⟨p,List.mem_cons_of_mem _ hp,hp'⟩

def highGeometry (p : NumericRow × CellData) : Prop :=
  let r := p.1
  let c := p.2
  106*128  ≤  c.lo  ∧  2*c.lo  ≤  r.lo  ∧  r.hi  ≤  2*c.hi  ∧  2*c.iz=r.iz  ∧  2*c.iy=r.iy  ∧ 
  1264  ≤  c.iz  ∧  4∣c.iz  ∧  4592  ≤  c.iy  ∧  c.iz  ≤  c.iy  ∧  3*r.hi  ≤  10*r.iy  ∧ 
  c.endpoint < c.markY  ∧  c.markY  ≤  c.root  ∧  c.root*c.k/c.K < c.H*c.k/2+1  ∧  c.posY  ≤  3*S

instance (p : NumericRow × CellData) : Decidable (highGeometry p) := by unfold highGeometry; infer_instance

def highGap (p : NumericRow × CellData) : Prop :=
  320*S^2 + 2*S*10^13*p.2.neg + (10^13+2)*p.2.tagY + (660201+p.1.fee)*2*S^2*10000 <
      9977*2*S^2*10^9

instance (p : NumericRow × CellData) : Decidable (highGap p) := by unfold highGap; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highPairs_continuous : highContinuous (106*256) (4600*256) highPairs=true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highPairs_checked : highPairs.all (fun p=>decide (highGeometry p ∧ highGap p))=true := by decide +kernel

theorem highPairs_cover {L : ℝ} (hL : 106 ≤ L) (hR : L < 4600) :
    ∃ p∈highPairs,(p.1.lo:ℝ)/256 ≤ L  ∧  L < p.1.hi/256 := by
  obtain ⟨p,hp,hl,hr⟩ := highContinuous_cover highPairs_continuous (x:=256*L) (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨p,hp,by linarith,by linarith⟩

theorem highPair_read {p : NumericRow × CellData} (hp : p∈highPairs) :
    p.1∈numericRows  ∧  p.2∈cells  ∧  highGeometry p  ∧  highGap p := by
  obtain ⟨h1,h2⟩ := alignHigh_mem hp
  exact ⟨h1,h2,of_decide_eq_true (List.all_eq_true.mp highPairs_checked p hp)⟩

lemma highGap_real {p : NumericRow × CellData} (hp : highGap p) :
    (16/1000000000000+(p.2.neg:ℝ)/S) +
      ((1+2/10000000000000)*(p.2.tagY:ℝ)/((S:ℝ)^2*2)+0.000640201) +
      (p.1.fee:ℝ)/10^9+1/50000 < 1-0.00230 := by
  unfold highGap at hp
  have h := (show (320:ℝ)*(S:ℝ)^2 + 2*(S:ℝ)*10^13*p.2.neg + (10^13+2)*(p.2.tagY:ℝ) +
    (660201+(p.1.fee:ℝ))*2*(S:ℝ)^2*10000 < 9977*2*(S:ℝ)^2*10^9 by exact_mod_cast hp)
  norm_num [S,priceScale] at h ⊢
  linarith only [h]

end Second.Flow.Compact

