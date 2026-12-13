import SpectralChen.AbsoluteMeshScale
import SpectralChen.AbsoluteClip
import SpectralChen.AbsoluteTests

/-! An affine lower bound for the reciprocal density multiplies the
quadratic gain. The product is a polynomial of degree at most five. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def columnDen := (100000:ℝ)^4 * 18000000^2 * Wave.c / 60^3
theorem columnDen_pos : 0 < columnDen := by norm_num [columnDen,Wave.c]

private theorem amgm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d = 400000) : a*b*c*d ≤ (100000:ℝ)^4 := by
  have h₁ : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h₂ : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h₃ : (a+b)/2*((c+d)/2) ≤ 100000^2 := by
    nlinarith [sq_nonneg ((a+b)-(c+d)),congrArg (fun x : ℝ => x^2) hs]
  rw [mul_assoc (a*b),show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₃ _

theorem inv_pos (x s : ℤ) : (0:ℝ) ≤ inv x s := by
  unfold inv
  exact_mod_cast (le_max_left _ _ : (0:ℤ) ≤ max 0 (300000 / (3*x+s)))

theorem lin_pos {c : Cell} {w : Tangent} (h : safe c w = true)
    {l : Corner → ℝ} (hl : Barycentric l) :
    0 ≤ lin w (X c l) (Y c l) (Z c l) := by
  let k := max (w.a*c.s) (max (w.b*c.s) (w.c*c.s))
  have hk : (w.a:ℝ)*c.x+w.b*c.y+w.c*c.z+k ≤ 400000 := by
    exact_mod_cast of_decide_eq_true h
  have ha : (w.a:ℝ)*c.s ≤ k := by exact_mod_cast (le_max_left _ _ : w.a*c.s ≤ k)
  have hb : (w.b:ℝ)*c.s ≤ k := by
    exact_mod_cast (le_max_of_le_right (le_max_left _ _) : w.b*c.s ≤ k)
  have hc : (w.c:ℝ)*c.s ≤ k := by
    exact_mod_cast (le_max_of_le_right (le_max_right _ _) : w.c*c.s ≤ k)
  unfold lin X Y Z
  linarith only [hk, mul_le_mul_of_nonneg_right ha (hl.nonneg 0),
    mul_le_mul_of_nonneg_right hb (hl.nonneg 1),mul_le_mul_of_nonneg_right hc (hl.nonneg 2),
    congrArg (fun x : ℝ => (k:ℝ)*x) (bary_sum hl)]

theorem slope_bounds (c : Cell) : -10 ≤ (slope c:ℝ)/1000 ∧ (slope c:ℝ)/1000 ≤ 4 := by
  have h : -10000 ≤ slope c := le_min (by norm_num) (le_max_left _ _)
  have h' : slope c ≤ 4000 := min_le_left _ _
  constructor <;> linarith [show (-10000:ℝ) ≤ slope c by exact_mod_cast h,
    show (slope c:ℝ) ≤ 4000 by exact_mod_cast h']

theorem real_readings {x y z : ℝ} (hs : x+y+z = 60) :
    let l := [x/60,y/60,z/60]
    ui x y z = 18000 * Real.sqrt Wave.c * Wave.U l ∧
      vi x y z = 18000 * Real.sqrt Wave.c * V₀ l := by
  have hn := (Real.sqrt_pos.mpr Wave.c_pos).ne'
  dsimp only [ui,vi,Wave.U,V₀,columnAt,numeratorAt]
  rw [fi_eq hs (by norm_num) (by norm_num), fi_eq hs (t:=21) (by norm_num) (by norm_num),
    gi_eq hs (by norm_num) (by norm_num), show (9:ℝ)/60 = Wave.c by norm_num [Wave.c],
    show (21:ℝ)/60 = e₀ by norm_num [e₀]]
  rw [mul_assoc (18000:ℝ),mul_div_cancel₀ _ hn,mul_assoc (18000:ℝ),mul_div_cancel₀ _ hn]
  unfold Wave.alpha Wave.j Wave.beta Wave.c e₀
  constructor <;> ring

theorem numerator_le {x y z : ℝ} (hs : x+y+z = 60) (c : Cell) :
    numerator (slope c) (ui x y z) (vi x y z) ≤
    18000000^2 * Wave.c * J₀ [x/60,y/60,z/60] := by
  obtain ⟨hu,hv⟩ := real_readings hs
  rw [hu,hv]
  let l := [x/60,y/60,z/60]
  have h := R_le (u:=Wave.U l) (v:=V₀ l) (slope_bounds c).1 (slope_bounds c).2
  have hp := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ 18000000^2 * Wave.c by have := Wave.c_pos; positivity)
  change _ ≤ 18000000^2 * Wave.c * (Q (Wave.U l) (V₀ l) - R (Wave.U l) (V₀ l))
  have hh (a b t : ℝ) : numerator t (18000 * Real.sqrt Wave.c * a)
      (18000 * Real.sqrt Wave.c * b) =
      18000000^2 * Wave.c * (Q a b - (a+t/1000*(b-a))^2) := by
    unfold numerator Q
    linear_combination -18000000^2 * ((0.3*a+0.7*b)^2 - (a+t/1000*(b-a))^2) *
      (Real.sq_sqrt Wave.c_pos.le).symm
  rw [hh]
  linarith only [hp]

private theorem scalar {x y z a b c d p j : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a*x+b*y+c*z+d = 400000) (hj : 0 ≤ j)
    (hp : p ≤ 18000000^2 * Wave.c * j) :
    a*b*c*(d*p) / columnDen ≤ j / (x/60*(y/60*(z/60))) := by
  have h := amgm (mul_nonneg ha hx.le) (mul_nonneg hb hy.le) (mul_nonneg hc hz.le) hd hs
  have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ a*b*c*d*x*y*z by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ 18000000^2 * Wave.c * j by have := Wave.c_pos; positivity)
  rw [div_le_div_iff₀ columnDen_pos (by positivity)]
  unfold columnDen
  linarith only [h₁,h₂]

theorem density_lower {c : Cell} (hc : Valid c) (hs : safe c (tangent c) = true)
    {l : Corner → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    let w := tangent c
    ENNReal.ofReal ((w.a:ℝ)*w.b*w.c * approx c w (slope c) l / columnDen) ≤
      rho J₀ (pieces c l) := by
  obtain ⟨hx,hy,hz⟩ := coord_positive hc hl hp
  have ht : ∀ t ∈ pieces c l, 0 < t := by simp [pieces,hx,hy,hz]
  dsimp only
  rw [rho,weighted,weighted_eq ht]
  simp only [pieces,List.prod_cons,List.prod_nil,mul_one]
  apply ENNReal.ofReal_le_ofReal
  exact scalar hx hy hz (inv_pos _ _) (inv_pos _ _) (inv_pos _ _) (lin_pos hs hl)
    (by unfold lin; ring) (QR_nonneg _ _) (numerator_le (coord_total c hc hl) c)

theorem column_local (c : Cell) (hc : Valid c) :
    ENNReal.ofReal ((columnScore c : ℝ) / ((base:ℝ)*columnDen)) ≤
      ∫⁻ r, rho J₀ (pieces c (coord 2 r)) ∂uniform 2 := by
  simp only [columnScore]
  split
  next h =>
    rcases le_total (sumNodes c (tangent c) (slope c)) 0 with ht|ht
    · rw [max_eq_left ht]
      simp
    rw [max_eq_right ht,show ∀ v : ℝ, v / ((base:ℝ)*columnDen) = v / base / columnDen
      from fun _ => by ring,exact_score hc,← integral_const_mul,← integral_div]
    refine (minorant ((((approx_poly hc _ _).exact (by decide)).1.const_mul _).div_const _)).trans
      (lintegral_mono_ae ?_)
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    exact density_lower hc h hr hr'.1
  simp

end SpectralChen.Absolute.Mesh

