import SpectralChen.AbsoluteMeshPoly

/-! Homogenizing the evaluations at a cubature node. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

private theorem part1_eq {d x : ℤ} (hd : 0 < (d:ℝ)) {u : ℝ} (hx : (x:ℝ) = d*u) (t : ℤ) :
    (part1 d t x : ℝ) = d * leg1 t u := by
  simp only [part1,leg1]
  push_cast
  rw [mul_sub,← ramp_scale hd.le,← ramp_scale hd.le]
  unfold Wave.ramp
  rw [hx]; ring_nf

private theorem part2_eq {d x : ℤ} (hd : 0 < (d:ℝ)) {u : ℝ} (hx : (x:ℝ) = d*u) (t : ℤ) :
    (part2 d t x : ℝ) = (d:ℝ)^2 * leg2 t u := by
  simp only [part2,leg2]
  push_cast
  rw [mul_sub,← mul_pow,← mul_pow,← ramp_scale hd.le,← ramp_scale hd.le]
  unfold Wave.ramp
  rw [hx]; ring_nf

theorem x1_eq {d x y z : ℤ} (hd : 0 < (d:ℝ)) {a b c : ℝ}
    (ha : (x:ℝ) = d*a) (hb : (y:ℝ) = d*b) (hc : (z:ℝ) = d*c) (t : ℤ) :
    (x1 d t x y z : ℝ) = d * fi t a b c := by
  simp only [x1, Int.cast_sub,part1_eq hd ha,part1_eq hd hb,part1_eq hd hc,fi]
  push_cast
  ring

private theorem x2_eq {d x y z : ℤ} (hd : 0 < (d:ℝ)) {a b c : ℝ}
    (ha : (x:ℝ) = d*a) (hb : (y:ℝ) = d*b) (hc : (z:ℝ) = d*c) (t : ℤ) :
    (x2 d t x y z : ℝ) = (d:ℝ)^2 * gi t a b c := by
  simp only [x2, Int.cast_sub,part2_eq hd ha,part2_eq hd hb,part2_eq hd hc,gi]
  push_cast
  ring

private theorem read_eq {d x y z : ℤ} (hd : 0 < (d:ℝ)) {a b c : ℝ}
    (ha : (x:ℝ) = d*a) (hb : (y:ℝ) = d*b) (hc : (z:ℝ) = d*c) :
    ((readings d x y z).1:ℝ) = (d:ℝ)^2 * ui a b c ∧
    ((readings d x y z).2:ℝ) = (d:ℝ)^2 * vi a b c := by
  simp only [readings,Int.cast_sub,Int.cast_add,Int.cast_mul,x1_eq hd ha hb hc,x2_eq hd ha hb hc,ui,vi]
  push_cast
  constructor <;> ring

theorem nodeScore_eq (c : Cell) (w : Tangent) (t : ℤ) (m : Node) (hm : Rule.valid m) :
    (weights m : ℝ) * approx c w t (Rule.eval m) = (localScore c w t m : ℝ) := by
  let d := (m.d:ℤ)
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  have hd : (0:ℝ) < d := by unfold d; exact_mod_cast hm.1
  have hx : (x:ℝ) = (d:ℝ) * X c (Rule.eval m) := by
    unfold x X
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  have hy : (y:ℝ) = (d:ℝ) * Y c (Rule.eval m) := by
    unfold y Y
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  have hz : (z:ℝ) = (d:ℝ) * Z c (Rule.eval m) := by
    unfold z Z
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  have hv := read_eq hd hx hy hz
  let p := readings d x y z
  let q := 300*p.1+700*p.2
  let r := 1000*p.1+t*(p.2-p.1)
  change (Rule.weights m : ℝ) * approx c w t (Rule.eval m) =
    ((m.weight * (d*d) * (400000*d-w.a*x-w.b*y-w.c*z) * (q*q-r*r) : ℤ) : ℝ)
  have hp : (p.1:ℝ) = _ := hv.1
  have hp' : (p.2:ℝ) = _ := hv.2
  have ht : (q:ℝ) = (d:ℝ)^2 * (300 * ui (X c (Rule.eval m)) (Y c (Rule.eval m)) (Z c (Rule.eval m))
      + 700 * vi (X c (Rule.eval m)) (Y c (Rule.eval m)) (Z c (Rule.eval m))) := by
    simp only [q,Int.cast_add,Int.cast_mul,hp,hp']; push_cast; ring
  have hr : (r:ℝ) = (d:ℝ)^2 * (1000 * ui (X c (Rule.eval m)) (Y c (Rule.eval m)) (Z c (Rule.eval m))
      + t * (vi (X c (Rule.eval m)) (Y c (Rule.eval m)) (Z c (Rule.eval m))
        - ui (X c (Rule.eval m)) (Y c (Rule.eval m)) (Z c (Rule.eval m)))) := by
    simp only [r,Int.cast_add,Int.cast_mul,Int.cast_sub,hp,hp']; push_cast; ring
  simp only [Rule.weights,approx,Int.cast_mul,Int.cast_sub,ht,hr,hx,hy,hz,d,lin,numerator]
  push_cast
  ring

theorem exact_score {c : Cell} (hc : Valid c) (w : Tangent) (t : ℤ) :
    (sumNodes c w t : ℝ) / base =
      (w.a:ℝ)*w.b*w.c * ∫ r, approx c w t (coord 2 r) ∂uniform 2 := by
  rw [((approx_poly hc w t).exact (by decide)).2,sumNodes,Int.cast_mul,Int.cast_mul,
    Int.cast_mul,Int.cast_list_sum,List.map_map,quadrature,mul_div_assoc]
  congr 1
  exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left
    (fun m hm => (nodeScore_eq c w t m (valid_nodes m hm)).symm))

end SpectralChen.Absolute.Mesh

