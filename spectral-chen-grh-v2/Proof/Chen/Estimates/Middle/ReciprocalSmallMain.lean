import Chen.Estimates.Middle.ReciprocalSmallScale
import Chen.Estimates.Middle.ReciprocalSmallRows

noncomputable section
namespace SignedReflection.Reciprocal.S08
open Window.Fast
open S09 (Row)
open Real SpectralChen.Intervals.Rows.Ordered Targets Finset
open SpectralChen.Resolvent.Finite (lower)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def err (z : ℕ) : ℕ :=
  match Small.marks.find? (fun t => 4*t.i=z) with
  | some t => t.e
  | none => 20000000

def valid (r : Row) : Bool :=
  let e := err r.iz
  debitAt r.iz e && decide (5376 ≤ r.hi ∧ 512 ≤ r.iz ∧ 1943 ≤ r.iy ∧
    2*r.iz + 2*r.iy ≤ r.hi ∧ r.hi+6 ≤ r.iz + 3*r.iy ∧
    0 < lower (r.iy-2) 256 ∧ priceM r.hi r.iz r.iy e = r.m ∧ priceS r.hi r.iz r.iy e = r.s)

theorem rows_valid : rows.all valid = true := by decide +kernel

theorem valid_bound (G : GRH) {r : Row} (hr : valid r = true) {d : Cell}
    (f : Fits d r.hi r.iz r.iy) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨he,a,b,c,h₁,h₂,hw,hm,hs⟩ := hr
  have g : Core r.hi r.iz r.iy := ⟨a,b,c,h₁,h₂⟩
  rw [←hm,←hs,←show ((Window.Fast.D:ℕ):ℝ) = 2^52 by norm_num [Window.Fast.D]]
  exact ⟨g.principal f he hw G hn hl,g.short_mass f he G N⟩

theorem row_bound (G : GRH) {r : Row} (hr : r ∈ rows) {d : Cell}
    (f : Fits d r.hi r.iz r.iy) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * ((r.m:ℝ)/2^52) ∧
    (∑ q ∈ d.short N, 1/(q:ℝ)) ≤ (r.s:ℝ)/2^52 :=
  valid_bound G (List.all_eq_true.mp rows_valid _ hr) f hn hl

#print axioms row_bound
end SignedReflection.Reciprocal.S08
