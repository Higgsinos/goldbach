import Chen.Estimates.Middle.ReciprocalTinyScale
import Chen.Estimates.Middle.ReciprocalTinyRows

noncomputable section
namespace SignedReflection.Reciprocal.S45
open Window.Fast
open S09 (Row)
open Real SpectralChen.Intervals.Rows.Ordered Targets Finset
open SpectralChen.Resolvent.Finite (lower)
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

def rows := S04.rows ++ S05.rows

def valid (r : Row) : Bool :=
  decide (5376 ≤ r.hi ∧ 512 ≤ r.iz ∧ 1943 ≤ r.iy ∧
    2*r.iz + 2*r.iy ≤ r.hi ∧ r.hi+6 ≤ r.iz + 3*r.iy ∧
    4 ∣ r.iz ∧ r.iz ≤ 1264 ∧ 1264+189+2*r.iy ≤ r.hi ∧
    0 < lower (r.iy-2) 256 ∧ tinyM r.hi r.iz r.iy = r.m ∧ tinyS r.hi r.iz r.iy = r.s)

theorem rows_valid : rows.all valid = true := by decide +kernel

theorem valid_bound (G : GRH) {r : Row} (hr : valid r = true) {d : Cell}
    (f : Fits d r.hi r.iz r.iy) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄,h₅,hw,hm,hs⟩ := hr
  have g : Tiny r.hi r.iz r.iy := ⟨⟨a,b,c,h₁,h₂⟩,h₃,h₄,h₅⟩
  rw [←hm,←hs,←show ((Window.Fast.D:ℕ):ℝ) = 2^52 by norm_num [Window.Fast.D]]
  exact ⟨g.principal f hw G hn hl,g.short_mass f G N⟩

theorem row_bound (G : GRH) {r : Row} (hr : r ∈ rows) {d : Cell}
    (f : Fits d r.hi r.iz r.iy) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 :=
  valid_bound G (List.all_eq_true.mp rows_valid _ hr) f hn hl

#print axioms row_bound
end SignedReflection.Reciprocal.S45
