import SpectralChen.CubatureInteger

/-!
# Packing tetrahedra by separating planes

A subtree supplies a measure, its mass, and an upper integral. Opposite
open half-spaces ensure that the sum is still dominated by Lebesgue
measure. At the root a single total mass identity proves coverage.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

theorem T.det_eq (v : T) :
    |(sides v.real).det| = (v.det:ℝ) / (D:ℝ)^3 := by
  rw [Matrix.det_fin_three,
    show sides v.real 0 0 = (v.a.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 1 = (v.b.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 2 = (v.c.real).1 - (v.d.real).1 from rfl,
    show sides v.real 1 0 = (v.a.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 1 = (v.b.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 2 = (v.c.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 2 0 = (v.a.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 1 = (v.b.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 2 = (v.c.real).2.2 - (v.d.real).2.2 from rfl]
  simp only [T.det,diff,P.real,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  rw [← abs_of_pos (show 0 < (D:ℝ)^3 from pow_pos Dpos 3),← abs_div]
  congr 1
  ring

def regionIn : List Plane → Set Triple
  | [] => chamber ∩ region
  | f::l => {p | 0 < f.real p} ∩ regionIn l

theorem measurable_in (l : List Plane) : MeasurableSet (regionIn l) := by
  induction l with
  | nil => exact measurable_chamber.inter measurable_region
  | cons f l ih =>
    have h : Measurable f.real := by unfold Plane.real; fun_prop
    exact (measurableSet_lt measurable_const h).inter ih

variable {v : T}

theorem T.mem_base (h : boundaries.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn [] := by
  simp only [boundaries,List.all_cons,Bool.and_eq_true] at h
  have hx := T.interior h.1 hl hp
  have hy := T.interior h.2.1 hl hp
  have hz := T.interior h.2.2.1 hl hp
  have hs := T.interior h.2.2.2.1 hl hp
  norm_num [Plane.real,D] at hx hy hz hs
  simp only [regionIn,mem_inter_iff,chamber,region,mem_ofPred,mem_Ioc]
  constructor
  · constructor <;> linarith
  refine ⟨⟨hx,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem T.mem_in (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn path := by
  induction path with
  | nil => exact T.mem_base h hl hp
  | cons f path ih =>
    rw [List.all_cons,Bool.and_eq_true] at hf
    exact ⟨T.interior hf.1 hl hp,ih hf.2⟩

def massScale : ℝ := 6 * (D:ℝ)^3

theorem mass_pos : 0 < massScale := mul_pos (by norm_num) (pow_pos Dpos _)

theorem cell_eq (v : T) : cellLaw v.real =
    ENNReal.ofReal (v.det / massScale) • (uniform 3).map (sampleCell v.real) := by
  rw [cellLaw,T.det_eq,massScale,div_div,mul_comm ((D:ℝ)^3)]

theorem cell_pack (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true) (hd : 0 < v.det) :
    cellLaw v.real ≤ volume.restrict (regionIn path) := by
  have he : (sides v.real).det ≠ 0 := by
    rw [← abs_ne_zero,T.det_eq]
    exact (div_pos (by exact_mod_cast hd) (pow_pos Dpos _)).ne'
  have ha : ∀ᵐ p ∂cellLaw v.real, p ∈ regionIn path := by
    rw [cell_eq]
    apply Measure.ae_smul_measure
    apply (ae_map_iff (p := fun x => x ∈ regionIn path)
      (sampleCell_measurable v.real).aemeasurable (measurable_in path)).mpr
    filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hi
    exact T.mem_in h hf hr hi.1
  exact (Measure.restrict_eq_self_of_ae_mem ha).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (law_bound he))

end SpectralChen.Endpoint.Mesh
