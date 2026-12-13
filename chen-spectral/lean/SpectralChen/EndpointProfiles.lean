import SpectralChen.IsometryCutoff
import SpectralChen.Budget

/-!
# The inward displacement on the entire shape space

Reversing the displacement adds one interval of width 10⁻¹⁶ to each of the
two longer profiles. The difference is measured before removing any layers.
-/

noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Endpoint
open Wave Shape

def b₀ : ℝ := 2/5
def e₀ : ℝ := 7/20
def B₀ (l : List ℝ) := X l b₀ / Real.sqrt a
def V₀ := columnAt e₀

lemma b₀_pos : 0 < b₀ := by norm_num [b₀]
lemma e₀_pos : 0 < e₀ := by norm_num [e₀]

theorem mem_B₀ : MemLp (wave B₀) 2 law :=
  (divisor (observation_mem zero_lt_one (stepClass 1 b₀)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b₀ a b₀_pos.le w).symm)

theorem mem_V₀ : MemLp (wave V₀) 2 law := mem_column e₀_pos

theorem norm_B₀ : (∫ w, wave B₀ w ^ 2 ∂law) = 4 := by
  unfold B₀
  rw [norm_X b₀_pos.le (by norm_num [b₀]) a_pos]
  norm_num [b₀,a]

theorem norm_V₀ : (∫ w, wave V₀ w ^ 2 ∂law) = normAt e₀ :=
  norm_column (by norm_num [c,e₀]) (by norm_num [e₀])

private theorem distance {f g : ℝ → ℝ} (hf : MemLp f 2 (seg 1)) (hg : MemLp g 2 (seg 1))
    {d : ℝ} (hd : 0 < d) :
    (∫ w, (observe 1 w (hf.toLp _) / Real.sqrt d -
      observe 1 w (hg.toLp _) / Real.sqrt d)^2 ∂law) = (∫ t, (f t - g t)^2 ∂seg 1) / d := by
  simp_rw [← sub_div, ← map_sub, ← MemLp.toLp_sub, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simpa only [Pi.sub_apply, ← sq] using congrArg (fun r => r / d)
    (gram zero_lt_one (hf.sub hg) (hf.sub hg))

private theorem strip_integral {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) (p : ℝ → ℝ) :
    (∫ t, ((Iic u).indicator p t - (Iic v).indicator p t)^2 ∂seg 1) =
      ∫ t in Ioc u v, (p t)^2 := by
  · have hr (t : ℝ) : ((Iic u).indicator p t - (Iic v).indicator p t)^2 =
        (Ioc u v).indicator (fun t => p t ^ 2) t := by
      by_cases h : t ≤ u
      · simp [h, h.trans huv, Set.indicator, not_lt.mpr h]
      · simp [h, Set.indicator, lt_of_not_ge h]
    simp_rw [hr]
    rw [seg, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hu hv)]

theorem row_difference :
    (∫ w, (wave B w - wave B₀ w)^2 ∂law) = gap/a := by
  unfold B B₀
  simp_rw [wave_X b a b_pos.le, wave_X b₀ a b₀_pos.le]
  rw [stepClass, stepClass, distance _ _ a_pos]
  unfold step
  rw [strip_integral b_pos.le (by norm_num [b₀]) (show b ≤ b₀ from b_le), setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul]
  norm_num [b₀, b, gap]

theorem column_difference :
    (∫ w, (wave V w - wave V₀ w)^2 ∂law) ≤ alpha^2 * gap / c := by
  change (∫ w, (wave (columnAt e) w - wave (columnAt e₀) w)^2 ∂law) ≤ _
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, column_observation e₀_pos]
  rw [distance _ _ c_pos]
  apply div_le_div_of_nonneg_right _ c_pos.le
  simp only [longProfileAt, sub_sub_sub_cancel_right]
  rw [strip_integral he.le (by norm_num [e₀]) (by norm_num [e,e₀,gap])]
  have hm : IntegrableOn (fun t : ℝ => (alpha-beta*t)^2) (Ioc e e₀) :=
    (show Continuous (fun t : ℝ => (alpha-beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  calc
    _ ≤ ∫ _ in Ioc e e₀, alpha^2 := by
      apply setIntegral_mono_on hm (integrable_const _) measurableSet_Ioc
      intro t ht
      have h₁ : 0 ≤ alpha-beta*t := by
        have h := ht.2
        norm_num [alpha,beta,j,c,e₀] at *
        linarith
      exact pow_le_pow_left₀ h₁
        (sub_le_self _ (mul_nonneg (by norm_num [beta]) (he.le.trans ht.1.le))) _
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
      norm_num [e₀,e,gap]

def cost₀ (w : Sample) := charge limitRatio (wave A w) (wave B₀ w)

theorem cost₀_integrable : Integrable cost₀ law := by
  have hm : Measurable (wave B₀) :=
    measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _
  exact charge_integrable limitRatio_ge measurable_A hm
    ((memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A)
    ((memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀)

def rows := {w : Sample | 2 ≤ w.1}
def cols := {w : Sample | 3 ≤ w.1}

theorem rows_measurable : MeasurableSet rows := measurableSet_le measurable_const measurable_fst
theorem cols_measurable : MeasurableSet cols := measurableSet_le measurable_const measurable_fst

theorem row_displacement (h : (∫ w in rows, cost₀ w ∂law) ≤ 0.08449 + 0.04312) :
    (∫ w, rowCost w ∂law) < 0.12762 := by
  let f := fun w => charge ratio (wave A w) (wave B w)
  have he : rowCost = rows.indicator f := by
    ext w
    by_cases hw : 2 ≤ w.1 <;> simp [rowCost, rows, Set.indicator, hw, f]
  have ha := (memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A
  have hb := (memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀
  have hd : Integrable (fun w => (wave B w-wave B₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_B.sub mem_B₀).aestronglyMeasurable).mp (mem_B.sub mem_B₀)
  have hf := charge_integrable (μ := law) ratio_ge measurable_A measurable_B ha
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  rw [he, integral_indicator rows_measurable]
  exact shifted_charge ha.integrableOn hb.integrableOn hd.integrableOn
    cost₀_integrable.integrableOn hf.integrableOn
    ((setIntegral_le_integral ha (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq norm_A)
    ((setIntegral_le_integral hb (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq norm_B₀)
    ((setIntegral_le_integral hd (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq row_difference)
    h

theorem column_displacement (h : (∫ w in cols, wave V₀ w ^ 2 ∂law) ≤ 0.06925284) :
    (∫ w, longCost w ∂law) < 0.06926 := by
  have he : longCost = cols.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases hw : 3 ≤ w.1 <;> simp [longCost, cols, Set.indicator, hw]
  have hd : Integrable (fun w => (wave V w-wave V₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_V.sub mem_V₀).aestronglyMeasurable).mp (mem_V.sub mem_V₀)
  rw [he, integral_indicator cols_measurable]
  exact shifted_square
    ((memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀).integrableOn
    ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V).integrableOn
    hd.integrableOn
    ((setIntegral_le_integral hd (Eventually.of_forall fun _ => sq_nonneg _)).trans column_difference) h

end SpectralChen.Endpoint
