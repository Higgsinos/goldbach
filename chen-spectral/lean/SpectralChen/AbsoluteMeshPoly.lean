import SpectralChen.AbsoluteMeshGrid

/-! Polynomial expressions on each triangle, in grid coordinates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def leg1 (t x : ℝ) := Wave.ramp (t-x) - Wave.ramp (t-(60-x))
def leg2 (t x : ℝ) := Wave.ramp (t-x)^2 - Wave.ramp (t-(60-x))^2
def fi (t x y z : ℝ) := t - leg1 t x - leg1 t y - leg1 t z
def gi (t x y z : ℝ) := t^2 - leg2 t x - leg2 t y - leg2 t z
def ui (x y z : ℝ) := 300 * fi 9 x y z
def vi (x y z : ℝ) := 129 * fi 21 x y z + 7 * gi 21 x y z - 60 * fi 9 x y z
def numerator (t u v : ℝ) := (300*u+700*v)^2 - (1000*u+t*(v-u))^2
def lin (w : Tangent) (x y z : ℝ) := 400000 - w.a*x - w.b*y - w.c*z
def approx (c : Cell) (w : Tangent) (t : ℝ) (l : Corner → ℝ) :=
  lin w (X c l) (Y c l) (Z c l) *
    numerator t (ui (X c l) (Y c l) (Z c l)) (vi (X c l) (Y c l) (Z c l))

theorem rampPoly (n a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 1 (fun l => Wave.ramp ((n:ℝ) - (a + b*l i))) := by
  refine (ramp_poly (n-a) (-b) (by omega) i).congr ?_
  intro l _
  push_cast
  ring_nf

theorem viaComplement (n a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 1 (fun l => Wave.ramp ((n:ℝ) - (60-(a + b*l i)))) := by
  refine (rampPoly n (60-a) (-b) (by omega) i).congr ?_
  intro l _
  push_cast
  ring_nf

theorem fi_poly {c : Cell} (hc : Valid c) (n : ℤ) :
    Poly 1 (fun l => fi n (X c l) (Y c l) (Z c l)) := by
  have hs : c.s = 1 ∨ c.s = -1 := hc.1.imp And.left And.left
  have h (a : ℤ) (i : Corner) := (rampPoly n a c.s hs i).sub (viaComplement n a c.s hs i)
  exact (((Poly.const _).sub (h c.x 0)).sub (h c.y 1)).sub (h c.z 2)

theorem gi_poly {c : Cell} (hc : Valid c) (n : ℤ) :
    Poly 2 (fun l => gi n (X c l) (Y c l) (Z c l)) := by
  have hs : c.s = 1 ∨ c.s = -1 := hc.1.imp And.left And.left
  have h (a : ℤ) (i : Corner) := (rampPoly n a c.s hs i).sq.sub (viaComplement n a c.s hs i).sq
  exact (((Poly.const _).sub (h c.x 0)).sub (h c.y 1)).sub (h c.z 2)

theorem approx_poly {c : Cell} (hc : Valid c) (w : Tangent) (t : ℝ) :
    Poly 5 (approx c w t) := by
  have h₉ : Poly 2 (fun l => fi 9 (X c l) (Y c l) (Z c l)) := by
    simpa using (fi_poly hc 9).weaken (by decide : 1 ≤ 2)
  have h₁ : Poly 2 (fun l => fi 21 (X c l) (Y c l) (Z c l)) := by
    simpa using (fi_poly hc 21).weaken (by decide : 1 ≤ 2)
  have h₂ : Poly 2 (fun l => gi 21 (X c l) (Y c l) (Z c l)) := by
    simpa using gi_poly hc 21
  have hu := h₉.scale 300
  have hv := ((h₁.scale 129).add (h₂.scale 7)).sub (h₉.scale 60)
  have hl : Poly 1 (fun l => lin w (X c l) (Y c l) (Z c l)) :=
    (((Poly.const _).sub ((coord_poly c.x c.s 0).scale _)).sub
      ((coord_poly c.y c.s 1).scale _)).sub ((coord_poly c.z c.s 2).scale _)
  exact hl.mul (((hu.scale 300).add (hv.scale 700)).sq.sub
    ((hu.scale 1000).add ((hv.sub hu).scale t)).sq)

theorem fi_eq {x y z t : ℝ} (hs : x+y+z = 60) (ht : 0 ≤ t) (hu : t ≤ 60) :
    fi t x y z = 60 * Wave.X [x/60,y/60,z/60] (t/60) := by
  have hr (a : ℝ) : Wave.ramp (a/60) = 1/60 * Wave.ramp a := by
    rw [← ramp_scale (by norm_num : (0:ℝ) ≤ 1/60),div_eq_inv_mul,one_div]
  rw [Wave.X,diff_three _ (by linarith),Wave.ramp_pos (by positivity),
    Wave.ramp_neg (show t/60-1 ≤ 0 by linarith)]
  have he (a : ℝ) : 1-a/60 = (60-a)/60 := by ring
  simp only [he,← sub_div,hr,fi,leg1]
  ring

theorem gi_eq {x y z t : ℝ} (hs : x+y+z = 60) (ht : 0 ≤ t) (hu : t ≤ 60) :
    gi t x y z = 3600 * Wave.Y [x/60,y/60,z/60] (t/60) := by
  have hr (a : ℝ) : Wave.ramp (a/60) = 1/60 * Wave.ramp a := by
    rw [← ramp_scale (by norm_num : (0:ℝ) ≤ 1/60),div_eq_inv_mul,one_div]
  rw [Wave.Y,diff_three _ (by linarith),Wave.ramp_pos (by positivity),
    Wave.ramp_neg (show t/60-1 ≤ 0 by linarith)]
  have he (a : ℝ) : 1-a/60 = (60-a)/60 := by ring
  simp only [he,← sub_div,hr,gi,leg2]
  ring

end SpectralChen.Absolute.Mesh

