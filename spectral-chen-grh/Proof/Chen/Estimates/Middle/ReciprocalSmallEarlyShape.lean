import Chen.Estimates.Middle.ReciprocalSmallLowRows
import Chen.Estimates.Upper.ReciprocalReflectShape
import SpectralChen.Reflection.GlobalOrderedMiddlePrice
import SpectralChen.Reflection.GlobalOrderedShort

noncomputable section
namespace SignedReflection.Reciprocal.S67
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Intervals.Rows.Ordered Real
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

def rows := S06.rows ++ S07.rows
def sizes (r : Row) : Bool := decide
  (7168 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ 8576 ∧ 20*r.hi ≤ 21*r.lo ∧
  624 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧ r.lo+10 ≤ 5*r.iy ∧
  2536 ≤ r.iy ∧ 2*r.iy+r.iz ≤ r.hi ∧ 3070+r.iz+r.iy ≤ r.hi ∧
  1000*r.hi+5198 ≤ 1000*r.iz+2599*r.iy ∧ 2096+2*r.iy ≤ r.hi ∧ 3*2^52 ≤ 16*r.m)

theorem all_sizes : rows.all sizes = true := by decide +kernel

structure Shape (r : Row) : Prop where
  base : 56 ≤ r.left
  high : (r.hi:ℝ)/128 ≤ 67
  height : (r.hi:ℝ)/128 ≤ 1.05*r.left
  zmin : 4.875 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ r.left/10
  leftlong : r.left/5 ≤ (r.iy:ℝ)/128-1/64
  ylow : 19.79 ≤ (r.iy:ℝ)/128-1/64
  order : (r.iy:ℝ)/128 ≤ (r.hi:ℝ)/128-(r.iz:ℝ)/128-(r.iy:ℝ)/128
  right : 24 ≤ (r.hi:ℝ)/128-(r.iz:ℝ)/128-(r.iy:ℝ)/128+1/64
  span : (r.hi:ℝ)/128-(r.iz:ℝ)/128-(r.iy:ℝ)/128+1/64 ≤ 1.599*((r.iy:ℝ)/128-1/64)
  spacing : 16.375 ≤ (r.hi:ℝ)/128-2*((r.iy:ℝ)/128)
  mass : 0.1875 ≤ val r.m
  bmin : 42 ≤ (r.hi:ℝ)/128

variable {r : Row}

lemma shape (hr : r ∈ rows) : Shape r := by
  have h := List.all_eq_true.mp all_sizes r hr
  unfold sizes at h
  obtain ⟨a,a',b,c,d,e,f,g,j,k,l,m,n⟩ := of_decide_eq_true h
  have h₁ : (7168:ℝ) ≤ r.lo := by exact_mod_cast a
  have h₂ : (r.hi:ℝ) ≤ 8576 := by exact_mod_cast b
  have h₃ : 20*(r.hi:ℝ) ≤ 21*r.lo := by exact_mod_cast c
  have h₄ : (624:ℝ) ≤ r.iz := by exact_mod_cast d
  have h₅ : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast e
  have h₆ : (r.lo:ℝ)+10 ≤ 5*r.iy := by exact_mod_cast f
  have h₇ : (2536:ℝ) ≤ r.iy := by exact_mod_cast g
  have h₈ : 2*(r.iy:ℝ)+r.iz ≤ r.hi := by exact_mod_cast j
  have h₉ : (3070:ℝ)+r.iz+r.iy ≤ r.hi := by exact_mod_cast k
  have h₁₀ : 1000*(r.hi:ℝ)+5198 ≤ 1000*r.iz+2599*r.iy := by exact_mod_cast l
  have h₁₁ : (2096:ℝ)+2*r.iy ≤ r.hi := by exact_mod_cast m
  have h₁₂ : (3:ℝ)*2^52 ≤ 16*r.m := by exact_mod_cast n
  have h₁₃ : (r.lo:ℝ) ≤ r.hi := by exact_mod_cast a'
  constructor
  · unfold S09.Row.left; linarith only [h₁]
  · linarith only [h₂]
  · unfold S09.Row.left; linarith only [h₃]
  · linarith only [h₄]
  · unfold S09.Row.left; linarith only [h₅]
  · unfold S09.Row.left; linarith only [h₆]
  · linarith only [h₇]
  · linarith only [h₈]
  · linarith only [h₉]
  · linarith only [h₁₀]
  · linarith only [h₁₁]
  · rw [S09.Row.val_eq, le_div_iff₀ (by positivity : (0:ℝ) < 2^52)]
    linarith only [h₁₂]
  · linarith only [h₁,h₁₃]

def cell (hr : r ∈ rows) : Cell where
  Z := r.iz/128
  Y := r.iy/128
  b := r.hi/128
  h := 1/64
  hpos := by norm_num
  bmin := by linarith only [(shape hr).bmin]
  zy := by
    have h := shape hr
    linarith only [h.zmax,h.leftlong,h.base]

lemma fits (hr : r ∈ rows) : Window.Fast.Fits (cell hr) r.hi r.iz r.iy := ⟨rfl,rfl,rfl,rfl⟩

theorem row_bound (G : Targets.GRH) (hr : r ∈ rows) {N : ℕ}
    (hn : 0 < N) (hl : log N ≤ (r.hi:ℝ)/128) :
    (cell hr).L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ (cell hr).short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 := by
  apply S08.valid_bound G _ (fits hr) hn hl
  rcases List.mem_append.mp hr with h|h
  · exact List.all_eq_true.mp S06.checked r h
  exact List.all_eq_true.mp S07.checked r h

end SignedReflection.Reciprocal.S67
