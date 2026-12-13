import SpectralChen.CubatureModel

/-!
# Exact scaling from real cubature to the integer scores
-/

noncomputable section
open MeasureTheory
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Wave

theorem ramp_scale {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : ramp (d*x) = d*ramp x := by
  rw [ramp,ramp,mul_max_of_nonneg _ _ hd,mul_zero]

theorem part_eq {d t : ℤ} (hd : 0 < (d:ℝ)) {x : ℝ} (he : (t:ℝ) = d*x) :
    (part d t : ℝ) = (d:ℝ)^2 * G x := by
  have hx (a : ℝ) : max (a*d - t) 0 = d*ramp (a-x) := by
    rw [← ramp_scale hd.le, ramp,he]
    ring_nf
  simp only [part,G]
  push_cast
  rw [hx,hx]
  ring

theorem delta_eq {d t : ℤ} (hd : 0 < (d:ℝ)) {x : ℝ} (he : (t:ℝ) = d*x) :
    (delta d t : ℝ) = (d:ℝ)^2 * D x := by
  rw [delta,Int.cast_sub,part_eq hd he,part_eq hd (x := 20-x), D,mul_sub]
  push_cast
  rw [he]
  ring

theorem value_eq {d x y z : ℤ} (hd : 0 < (d:ℝ)) {a b c : ℝ}
    (ha : (x:ℝ) = d*a) (hb : (y:ℝ) = d*b) (hc : (z:ℝ) = d*c) :
    (value d x y z : ℝ) = (d:ℝ)^2 * F a b c := by
  simp only [value, Int.cast_sub,delta_eq hd ha,delta_eq hd hb,delta_eq hd hc, F]
  push_cast
  ring

theorem quad_eval (q : Q) (m : Node) (hm : Rule.valid m) :
    (q.eval m.x m.y m.z : ℝ) = (m.d : ℝ)^2 * quad q (Rule.eval m) := by
  have hd : (0:ℝ) < m.d := by exact_mod_cast hm.1
  simp [Q.eval,quad,Rule.eval]
  field_simp

theorem score_node (c : Cell) (q : Q) (m : Node) (hm : Rule.valid m) :
    (weights m : ℝ) * model c q (Rule.eval m) = (nodeScore c q m : ℝ) := by
  let d := (m.d:ℤ)
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  let p := q.eval m.x m.y m.z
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
  change (weights m : ℝ) * model c q (Rule.eval m) =
    ((m.weight * (8*scale*value d x y z*p*(d*d*d) - x*y*z*(p*p)) : ℤ) : ℝ)
  simp only [Rule.weights,model,Int.cast_mul,Int.cast_sub,value_eq hd hx hy hz,
    hx,hy,hz,p,quad_eval q m hm,d]
  push_cast
  ring

theorem score_eq {c : Cell} (hc : c.valid) (q : Q) :
    (∫ r, model c q (coord 2 r) ∂uniform 2) = (score c q : ℝ) / base := by
  rw [((model_poly hc q).exact le_rfl).2,score,Int.cast_list_sum,List.map_map,quadrature]
  exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left
    (fun m hm => score_node c q m (valid_nodes m hm)))

end SpectralChen.Endpoint.Dual
