import SpectralChen.AbsoluteMeshAffine

/-! Row means and the exact third moment of the product of the lengths.
The denominator can vanish on a side of the triangle. Only positivity
in the interior is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def vx (c : Cell) (i : Corner) : ℝ := (vertex c i).x
def vy (c : Cell) (i : Corner) : ℝ := (vertex c i).y
def vz (c : Cell) (i : Corner) : ℝ := (vertex c i).z
def prod (c : Cell) (l : Corner → ℝ) :=
  blend l (vx c) * (blend l (vy c) * blend l (vz c)) / 60^3

theorem prod_eq (c : Cell) {l : Corner → ℝ} (hl : Barycentric l) :
    prod c l = (pieces c l).prod := by
  have hx : vx c = fun i => X c (e i) := funext fun i => (vertex_coords c i).1
  have hy : vy c = fun i => Y c (e i) := funext fun i => (vertex_coords c i).2.1
  have hz : vz c = fun i => Z c (e i) := funext fun i => (vertex_coords c i).2.2
  rw [prod,hx,hy,hz]
  simp only [X,Y,Z]
  rw [blend_poly (coord_poly _ _ _) hl,blend_poly (coord_poly _ _ _) hl,
    blend_poly (coord_poly _ _ _) hl]
  simp only [pieces,List.prod_cons,List.prod_nil,X,Y,Z]
  ring

theorem positive {c : Cell} (hc : Valid c) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : ∀ t ∈ pieces c l, 0 < t := by
  obtain ⟨hx,hy,hz⟩ := coord_positive hc hl hp
  simp [pieces,hx,hy,hz]

theorem product_average {c : Cell} (hc : Valid c) :
    Integrable (fun r => prod c (coord 2 r)) (uniform 2) ∧
    (∫ r, prod c (coord 2 r) ∂uniform 2) = volumeNum c / 60 / 60^3 := by
  have he := triangle_weighted (vx c) (vy c) (vz c)
  refine ⟨he.1.div_const _,?_⟩
  unfold prod
  rw [integral_div,he.2]
  rcases hc.1 with ⟨hs,_⟩|⟨hs,_⟩ <;>
    norm_num [volumeNum,blend,bilinear,Fin.sum_univ_succ,vx,vy,vz,vertex,hs] <;> ring

theorem row_average (c : Cell) :
    Integrable (fun r => blend (coord 2 r) (cv c) / 600000) (uniform 2) ∧
    (∫ r, blend (coord 2 r) (cv c) / 600000 ∂uniform 2) = count c / 3 / 600000 := by
  let one := fun _ : Corner => (1:ℝ)
  have he := triangle_weighted (cv c) one one
  have hh : (fun r => blend (coord 2 r) (cv c) * (blend (coord 2 r) one * blend (coord 2 r) one))
      =ᵐ[uniform 2] (fun r => blend (coord 2 r) (cv c)) := by
    filter_upwards [coord_barycentric 2] with r hr
    have ho : blend (coord 2 r) one = 1 := by simp [blend,one,hr.total]
    rw [ho,one_mul,mul_one]
  refine ⟨(he.1.congr hh).div_const _,?_⟩
  rw [integral_div,← integral_congr_ae hh,he.2]
  norm_num [count,one,blend,bilinear,Fin.sum_univ_succ,cv]
  ring

theorem rounded {c : Cell} (hc : Valid c) (h : 0 < volumeNum c) :
    ((400 * (count c)^2 / volumeNum c : ℤ) : ℝ) / 100000000 ≤
      (∫ r, blend (coord 2 r) (cv c) / 600000 ∂uniform 2)^2 /
      ∫ r, prod c (coord 2 r) ∂uniform 2 := by
  have hp : (0:ℝ) < volumeNum c := by exact_mod_cast h
  have he : ((400 * (count c)^2 / volumeNum c : ℤ) : ℝ) * volumeNum c ≤
      (400:ℝ) * (count c:ℝ)^2 := by
    exact_mod_cast Int.ediv_mul_le (400*(count c)^(2:ℕ)) h.ne'
  rw [(row_average c).2,(product_average hc).2]
  field_simp
  linarith only [he]

theorem row_local (c : Cell) (hc : Valid c) :
    ENNReal.ofReal ((rowScore c : ℝ) / 100000000) ≤
      ∫⁻ r, rho Phi₀ (pieces c (coord 2 r)) ∂uniform 2 := by
  have hp : ∀ᵐ r ∂uniform 2, 0 < prod c (coord 2 r) := by
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    rw [prod_eq c hr]
    exact List.prod_pos (positive hc hr hr'.1)
  unfold rowScore
  split
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hh : checks c := by
      intro i
      fin_cases i
      · exact h.1.1.1
      · exact h.1.1.2
      exact h.1.2
    refine (ENNReal.ofReal_le_ofReal (rounded hc h.2)).trans ?_
    refine (lower_cell (row_average c).1 (product_average hc).1 hp).trans (lintegral_mono_ae ?_)
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    have hg := positive hc hr hr'.1
    rw [rho,weighted,weighted_eq hg,prod_eq c hr]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (interpolated hc hh hr) (List.prod_pos hg).le)
  simp

end SpectralChen.Absolute.Mesh

