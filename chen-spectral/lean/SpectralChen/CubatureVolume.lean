import SpectralChen.CubatureMesh
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume normalization in three dimensions

The law of three ordered marks is restriction of Lebesgue measure to
the chamber. The image of the uniform simplex under any nonsingular
affine chart, weighted by its tetrahedral volume, is dominated by
ambient Lebesgue measure. Both normalizations include the factorial.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape Endpoint

def region : Set Triple :=
  {p | p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2.1 ∈ Ioc 0 (1-p.1) ∧ p.2.2 ∈ Ioc 0 (1-p.1-p.2.1)}

theorem measurable_region : MeasurableSet region := by
  simp only [region, mem_Ioc]
  repeat' first | apply MeasurableSet.inter | rw [ofPred_and]
  all_goals first | apply measurableSet_le | apply measurableSet_lt
  all_goals fun_prop

theorem volume_eq : simplex3 = volume.restrict region := by
  ext s hs
  let f := s.indicator (1 : Triple → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable (region.indicator f) := hf.indicator measurable_region
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, simplex3_eq hf,
    ← lintegral_indicator measurable_region]
  change _ = ∫⁻ p, region.indicator f p ∂(volume.prod (volume.prod volume))
  rw [lintegral_prod _ hg.aemeasurable]
  simp only [simplex,pad,marks,push,seg]
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  rw [lintegral_prod (fun y : ℝ × ℝ => region.indicator f (x,y)) (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hx,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioc (0:ℝ) (1-x)
    · rw [indicator_of_mem hy,← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      simp only [indicator,region,mem_ofPred,hx,hy,true_and]
    · simp only [indicator,region,mem_ofPred,hx,hy,false_and,true_and,
        ite_false,lintegral_zero]
  · simp only [indicator,region,mem_ofPred,hx,false_and,ite_false,lintegral_zero]

theorem chamber_mass : simplex3.restrict chamber univ = 1 / 36 := by
  have hu : (6:ℝ≥0∞) * simplex3 univ = 1 := by
    rw [simplex3,Measure.map_apply marks_measurable MeasurableSet.univ,preimage_univ]
    have h : uniform 3 univ = 1 := measure_univ
    simpa [uniform, Nat.factorial, smul_apply,smul_eq_mul] using h
  have hs := sorted_integral (F := fun _ => 1) measurable_const
  simp only [six,lintegral_const] at hs
  norm_num at hs
  rw [hs,← mul_assoc] at hu
  have h := congrArg (fun x : ℝ≥0∞ => (36:ℝ≥0∞)⁻¹ * x) hu
  norm_num [← mul_assoc, div_eq_mul_inv] at h ⊢
  rwa [ENNReal.inv_mul_cancel (by norm_num : (36:ℝ≥0∞) ≠ 0) (by norm_num),one_mul] at h

def coordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Triple where
  toFun y := (y 0,y 1,y 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

def sides (v : Vert → Triple) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => coordEquiv.symm (v j.castSucc - v 3) i

def linear (v : Vert → Triple) : Triple →ₗ[ℝ] Triple :=
  coordEquiv.toLinearMap.comp ((sides v).toLin'.comp coordEquiv.symm.toLinearMap)

theorem det_linear (v : Vert → Triple) : LinearMap.det (linear v) = (sides v).det :=
  (LinearMap.det_conj (sides v).toLin' coordEquiv).trans (LinearMap.det_toLin' _)

def chart (v : Vert → Triple) (p : Triple) := v 3 + linear v p

theorem measurable_chart (v : Vert → Triple) : Measurable (chart v) :=
  measurable_const.add (linear v).continuous_of_finiteDimensional.measurable

theorem sample_eq (v : Vert → Triple) :
    sampleCell v =ᵐ[uniform 3] chart v ∘ marks := by
  filter_upwards [coord_barycentric 3] with r hr
  have h := hr.total
  simp [Fin.sum_univ_succ,coord] at h
  have he : r 3 = 1-r 0-r 1-r 2 := by linarith
  have hf (p : Triple) : coordEquiv.symm p = ![p.1,p.2.1,p.2.2] := rfl
  have hg (p : Fin 3 → ℝ) : coordEquiv p = (p 0,p 1,p 2) := rfl
  ext <;> simp [sampleCell,point,blend,coord,chart,linear,marks,hf,hg,
    sides,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_succ,he] <;> ring

def cellLaw (v : Vert → Triple) :=
  ENNReal.ofReal (|(sides v).det| / 6) • (uniform 3).map (sampleCell v)

theorem law_bound {v : Vert → Triple} (h : (sides v).det ≠ 0) :
    cellLaw v ≤ volume := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : Measure.IsAddHaarMeasure (volume : Measure Triple) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
    infer_instance
  have hm : Measurable (linear v) := (linear v).continuous_of_finiteDimensional.measurable
  have hn : LinearMap.det (linear v) ≠ 0 := by rwa [det_linear]
  have he : volume.map (chart v) = ENNReal.ofReal |(sides v).det⁻¹| • volume := by
    rw [show chart v = (fun p => v 3 + p) ∘ linear v from rfl, ← Measure.map_map (by fun_prop) hm,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hn, det_linear,
      Measure.map_smul _ (by fun_prop),map_add_left_eq_self]
  have h₁ : (uniform 3).map (sampleCell v) = (6:ℝ≥0∞) • simplex3.map (chart v) := by
    rw [Measure.map_congr (sample_eq v),← Measure.map_map (measurable_chart v) marks_measurable,
      uniform,Measure.map_smul _ marks_measurable.aemeasurable,
      Measure.map_smul _ (measurable_chart v).aemeasurable]
    norm_num [Nat.factorial,simplex3]
  have h₂ : simplex3.map (chart v) ≤ volume.map (chart v) :=
    Measure.map_mono (by rw [volume_eq]; exact Measure.restrict_le_self) (measurable_chart v)
  rw [cellLaw,h₁,smul_smul]
  refine (_root_.smul_le_smul_left _ h₂).trans ?_
  rw [he,smul_smul,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),abs_inv,
    show |(sides v).det| / 6 * 6 * |(sides v).det|⁻¹ = 1 by
      have hd := abs_ne_zero.mpr h
      field_simp, ENNReal.ofReal_one,one_smul]

end SpectralChen.Cubature
