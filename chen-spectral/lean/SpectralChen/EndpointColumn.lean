import SpectralChen.EndpointPair
import SpectralChen.EndpointTriple

/-!
# Unconditional upper bound on the column integral

The two low-layer estimates are proved inside Lean. The identity for the
total norm and the error of moving the endpoint are applied on the complete
shape measure.
-/

noncomputable section
open MeasureTheory
namespace SpectralChen.Endpoint
open Shape Wave

theorem table_of_rows (h₁ : third ≤ 0.08448049) (h₂ : high ≤ 0.04311362) : Table :=
  table_of_three h₁ h₂ (le_trans (by norm_num) massV_three)

theorem column_endpoint : (∫ w in cols, wave V₀ w ^ 2 ∂law) < 0.069252618 := by
  rw [split_column]
  norm_num [c]
  linarith only [massV_two,massV_three]

theorem column_sharp : columnIntegral < 0.06925269 := by
  rw [columnIntegral,long_shape_integral]
  have he : longCost = cols.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases hw : 3 ≤ w.1 <;> simp [longCost,cols,Set.indicator,hw]
  rw [he, integral_indicator cols_measurable]
  have hd : Integrable (fun w => (wave V w - wave V₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_V.sub mem_V₀).aestronglyMeasurable).mp (mem_V.sub mem_V₀)
  have hd' := (setIntegral_le_integral (s := cols) hd
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans column_difference
  have hz := ((memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀).integrableOn
    (s := cols)
  have hz' := ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V).integrableOn
    (s := cols)
  have h₁ := hz.const_mul (0.00000002 : ℝ)
  have h₂ := (hd.integrableOn (s := cols)).const_mul (50000001 : ℝ)
  have h := integral_mono hz' (hz.add (h₁.add h₂)) (fun w => square_upper (wave V₀ w) (wave V w))
  simp only [Pi.add_apply] at h
  erw [integral_add hz (h₁.add h₂),integral_add h₁ h₂,integral_const_mul,
    integral_const_mul] at h
  norm_num [alpha,j,beta,gap,c] at hd'
  linarith only [hd',column_endpoint,h]

theorem column_bound : columnIntegral < 0.06926 :=
  column_sharp.trans (by norm_num)

theorem ordinary_of_rows (ha : CompactMoments shapeSections Shape.K)
    (h : third + high ≤ 0.12761) : EventuallyChen := by
  refine ordinary_of_compact ha ?_ column_bound.le
  rw [rowIntegral,row_shape_integral]
  apply le_of_lt
  apply row_displacement
  rw [split_row]
  linarith only [h]

end SpectralChen.Endpoint
