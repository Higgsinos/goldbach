import SpectralChen.CubatureScale

/-!
# Pointwise minorant for the three-factor column

All variables inside the triangle are strictly positive. The formula is
only used under the uniform measure, where this holds almost everywhere.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Shape

theorem ramp_reduce (x : ℝ) :
    G (20*x) = 2000 * ((43/100)*Wave.ramp (7/20-x) +
      7/5 * Wave.ramp (7/20-x)^2 - (1/5)*Wave.ramp (3/20-x)) := by
  rw [G, show 7-20*x = 20*(7/20-x) by ring, show 3-20*x = 20*(3/20-x) by ring,
    ramp_scale (by norm_num : (0:ℝ) ≤ 20), ramp_scale (by norm_num : (0:ℝ) ≤ 20)]
  ring

theorem diff_three (φ : ℝ → ℝ) {x y z : ℝ} (h : x+y+z = 1) (t : ℝ) :
    Wave.diff φ [x,y,z] t =
      φ t - φ (t-x) - φ (t-y) - φ (t-z)
        + φ (t-(1-x)) + φ (t-(1-y)) + φ (t-(1-z)) - φ (t-1) := by
  simp only [Wave.diff]
  rw [show t-x-y-z = t-1 by linarith,show t-x-y = t-(1-z) by linarith,
    show t-x-z = t-(1-y) by linarith,show t-y-z = t-(1-x) by linarith]
  ring

theorem numerator_three {x y z : ℝ} (h : x+y+z = 1) :
    F (20*x) (20*y) (20*z) = 2000 * numeratorAt e₀ [x,y,z] := by
  have he (t : ℝ) : 20-20*t = 20*(1-t) := by ring
  simp only [F,D,he,ramp_reduce,numeratorAt,Wave.X,Wave.Y,diff_three _ h,
    Wave.ramp_pos e₀_pos.le, Wave.ramp_pos Wave.c_pos.le,
    Wave.ramp_neg (show e₀-1 ≤ 0 by norm_num [e₀]),
    Wave.ramp_neg (show Wave.c-1 ≤ 0 by norm_num [Wave.c])]
  unfold Wave.alpha Wave.beta Wave.j Wave.c e₀
  ring

def denom : ℝ := 8000 * (scale:ℝ)^2 * Wave.c

theorem denom_pos : 0 < denom := by norm_num [denom,scale,Wave.c]

def parts (c : Cell) (l : Corner → ℝ) := [X c l/20, Y c l/20, Z c l/20]

theorem coord_sum (c : Cell) (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    X c l + Y c l + Z c l = 20 := by
  have he : (c.x:ℝ) + c.y + c.z + c.s = 20 := by exact_mod_cast hc.2
  unfold X Y Z
  linarith only [he,congrArg (fun t => (c.s:ℝ)*t) (bary_sum hl)]

theorem coord_pos {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < X c l ∧ 0 < Y c l ∧ 0 < Z c l := by
  unfold X Y Z
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [bary_sum hl,hp 1,hp 2], by linarith [bary_sum hl,hp 0,hp 2],
      by linarith [bary_sum hl,hp 0,hp 1]⟩

theorem minorant_scalar (f p : ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (8*(scale:ℝ)*f*p - x*y*z*(p*p)) / denom ≤
      ((f/2000)^2/Wave.c) / (x/20*(y/20*(z/20))) := by
  have hc := Wave.c_pos
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold denom
  field_simp
  nlinarith only [sq_nonneg (4*(scale:ℝ)*f-x*y*z*p)]

theorem model_le {c : Cell} (hc : c.valid) (q : Q) {l : Corner → ℝ}
    (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    ENNReal.ofReal (model c q l / denom) ≤ columnDensity (parts c l) := by
  obtain ⟨hx,hy,hz⟩ := coord_pos hc hl hp
  have hn : ∀ t ∈ parts c l, 0 < t := by
    simp [parts,hx,hy,hz]
  have he : numeratorAt e₀ (parts c l) = F (X c l) (Y c l) (Z c l) / 2000 := by
    have hs : X c l / 20 + Y c l / 20 + Z c l / 20 = 1 := by linarith [coord_sum c hc hl]
    have hv := numerator_three hs
    rw [show 20*(X c l/20) = X c l by ring,show 20*(Y c l/20) = Y c l by ring,
      show 20*(Z c l/20) = Z c l by ring] at hv
    unfold parts
    linarith only [hv]
  rw [column_eq hn,V₀,columnAt,div_pow,Real.sq_sqrt Wave.c_pos.le,he]
  simp only [parts,List.prod_cons,List.prod_nil,mul_one]
  exact ENNReal.ofReal_le_ofReal (minorant_scalar _ _ hx hy hz)

theorem score_le {c : Cell} (hc : c.valid) (q : Q) :
    ENNReal.ofReal ((score c q : ℝ) / base / denom) ≤
      ∫⁻ r, columnDensity (parts c (coord 2 r)) ∂uniform 2 := by
  rw [← score_eq hc,← integral_div]
  refine (minorant (((model_poly hc q).exact le_rfl).1.div_const denom)).trans
    (lintegral_mono_ae ?_)
  filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
  exact model_le hc q hr hr'.1

end SpectralChen.Endpoint.Dual
