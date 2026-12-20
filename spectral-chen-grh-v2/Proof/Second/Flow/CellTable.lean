import Second.Flow.CellChunk00
import Second.Flow.CellChunk01
import Second.Flow.CellChunk02
import Second.Flow.CellChunk03
import Second.Flow.CellChunk04
import Second.Flow.CellChunk05

namespace Second.Flow.Compact

def cells : List CellData := CellChunk00 ++ CellChunk01 ++ CellChunk02 ++ CellChunk03 ++ CellChunk04 ++ CellChunk05
def continuous (a b : ℕ) : List CellData → Bool
  | [] => decide (a=b)
  | c::cs => decide (c.lo=a ∧ a<c.hi) && continuous c.hi b cs

lemma continuous_cover {a b : ℕ} {cs : List CellData} (h : continuous a b cs=true)
    {x : ℝ} (hl : (a:ℝ)≤ x) (hr : x<b) : ∃ c∈cs,(c.lo:ℝ)≤ x ∧ x<c.hi := by
  induction cs generalizing a with
  | nil =>
    have he : a=b := of_decide_eq_true h
    subst b
    linarith
  | cons c cs ih =>
    simp only [continuous,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hx : x<c.hi
    · exact ⟨c,by simp,by simpa [h.1.1] using hl,hx⟩
    · obtain ⟨r,hr,hr'⟩ := ih h.2 (le_of_not_gt hx)
      exact ⟨r,List.mem_cons_of_mem _ hr,hr'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cells_continuous : continuous (56*128) (4600*128) cells=true := by decide +kernel

theorem cells_cover {x : ℝ} (hl : 56≤ x) (hr : x<4600) :
    ∃ c∈cells,(c.lo:ℝ)/128≤ x ∧ x<c.hi/128 := by
  obtain ⟨c,hc,h1,h2⟩ := continuous_cover cells_continuous (x:=128*x) (by push_cast; linarith)
    (by push_cast; linarith)
  exact ⟨c,hc,by linarith,by linarith⟩

def geometryTest (c : CellData) : Bool := decide
  (56*128≤ c.lo ∧ c.lo<c.hi ∧ c.hi≤128*c.H ∧ c.H≤4600 ∧
    c.K∣32 ∧ 0<c.K ∧ ((c.k=1 ∧ 2∣c.H) ∨ c.k=2 ∨ c.k=4 ∨ c.k=8) ∧
    128*c.endpoint=c.iz*c.K ∧ 128*c.markY=c.iy*c.K ∧
    c.root=c.lo*c.K/256 ∧ 10*c.iz≤ c.lo ∧ 624≤ c.iz ∧
    2*c.iy≤ c.lo ∧ c.hi≤ c.iz+3*c.iy ∧ c.hi≤19*c.iz ∧ c.hi<13*c.iz ∧
    c.endpoint<c.pairCut ∧ 2*c.pairCut*128+2*c.iy*c.K≤ c.lo*c.K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cells_geometry : cells.all geometryTest=true := by decide +kernel

theorem cell_geometry {c : CellData} (hc : c∈cells) :
    56*128≤ c.lo ∧ c.lo<c.hi ∧ c.hi≤128*c.H ∧ c.H≤4600 ∧
    c.K∣32 ∧ 0<c.K ∧ ((c.k=1 ∧ 2∣c.H) ∨ c.k=2 ∨ c.k=4 ∨ c.k=8) ∧
    128*c.endpoint=c.iz*c.K ∧ 128*c.markY=c.iy*c.K ∧
    c.root=c.lo*c.K/256 ∧ 10*c.iz≤ c.lo ∧ 624≤ c.iz ∧
    2*c.iy≤ c.lo ∧ c.hi≤ c.iz+3*c.iy ∧ c.hi≤19*c.iz ∧ c.hi<13*c.iz ∧
    c.endpoint<c.pairCut ∧ 2*c.pairCut*128+2*c.iy*c.K≤ c.lo*c.K := by
  have h := List.all_eq_true.mp cells_geometry c hc
  exact of_decide_eq_true h

end Second.Flow.Compact