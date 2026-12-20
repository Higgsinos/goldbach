import Chen.Estimates.Common.ReciprocalWindow
import Chen.Estimates.Common.Reciprocal

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
set_option maxHeartbeats 1000000
variable (d : Cell) {a b X t A : ℝ}

lemma continuous_W : Continuous d.W := by
  have he : Cell.w = fun y : ℝ => max 0 (y*(1-y)) := by
    ext y
    unfold Cell.w
    split
    · rename_i h
      exact (max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))).symm
    · rename_i h
      symm
      apply max_eq_left
      rcases lt_or_ge y 0 with h'|h'
      · exact mul_nonpos_of_nonpos_of_nonneg h'.le (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos h' (by have := not_le.mp (fun hh => h ⟨h',hh⟩); linarith)
  unfold Cell.W Cell.correction
  rw [he]
  have := d.bpos
  fun_prop

lemma W_integrable (ha : 1 < a) (y b : ℝ) :
    IntegrableOn (fun s => d.W (s/y)/log s) (Set.Ioc a b) := by
  have hc : ContinuousOn (fun s => d.W (s/y)/log s) (Set.Icc a b) := by
    intro s hs
    have hs' := ha.trans_le hs.1
    have hp : 0 < s := by linarith
    have hl := log_pos hs'
    exact (((continuous_W d).continuousAt.comp ((show ContinuousAt (fun u : ℝ => u/y) s by fun_prop))).div
      (continuousAt_log hp.ne') hl.ne').continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

def U (a b X t : ℝ) := ∫ s in Set.Ioc a b, d.W (s/(X/t))/log s

lemma U_integrable (ha : 1 < a) (b X : ℝ) :
    IntegrableOn (fun t => U d a b X t / log t) (Set.Ioc a b) := by
  let f := fun p : ℝ × ℝ => d.W (p.2/(X/p.1))/log p.2/log p.1
  have hf : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc a b) := by
    intro p hp
    have h₁ := ha.trans_le hp.1.1
    have h₂ := ha.trans_le hp.2.1
    have hp₁ : 0 < p.1 := by linarith
    have hp₂ : 0 < p.2 := by linarith
    have hl₁ := log_pos h₁
    have hl₂ := log_pos h₂
    have hc := continuous_W d
    apply ContinuousAt.continuousWithinAt
    unfold f
    simp only [div_div_eq_mul_div]
    fun_prop (disch := positivity)
  have hi : Integrable f ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h := hi.integral_prod_left
  simp only [f,integral_div] at h
  exact h

lemma t3_section (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X)
    (ht : t ∈ Set.Icc (exp A) (X / exp A)) (s : Finset ℕ) (hs : s ⊆ d.long) :
    (∑ n ∈ s, d.G (log n) * d.W (n/(X/t))) ≤ U d (exp A) (X/exp A) X t + X/t * loss A := by
  have ha := exp_pos A
  have hp := ha.trans_le ht.1
  have ha' := one_lt_exp_iff.mpr (by linarith : 0 < A)
  have hx : exp A ≤ X/t := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ ha).mp ht.2
  apply (t3 d g hh hA hl hb hx s hs).trans
  apply add_le_add_left
  apply setIntegral_mono_set (W_integrable d ha' (X/t) (X/exp A))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact div_nonneg (d.W_bounds _).1 (log_pos (ha'.trans hx.1)).le
  · exact Filter.Eventually.of_forall fun x hx =>
      ⟨hx.1,hx.2.trans (div_le_div_of_nonneg_left hX.le ha ht.1)⟩

lemma error_int (ha : 1 < a) (b C : ℝ) :
    IntegrableOn (fun s => C / s / log s) (Set.Ioc a b) := by
  have hc : ContinuousOn (fun s => C / s / log s) (Set.Icc a b) := by
    intro s hs
    have hs' := ha.trans_le hs.1
    have hp : 0 < s := by linarith
    have hl := log_pos hs'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma error_eval (ha : 1 < a) (hab : a ≤ b) (C : ℝ) :
    (∫ s in Set.Ioc a b, C/s/log s) = C * log (log b / log a) := by
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun y => C * log (log y)) (C/s/log s) s := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hp := ha.trans_le hs.1
    have hp' : 0 < s := by linarith
    have hl := log_pos hp
    convert (((hasDerivAt_log hp'.ne').log hl.ne').const_mul C) using 1
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (error_int ha b C))
  rw [intervalIntegral.integral_of_le hab] at hi
  rw [hi,log_div (log_pos (ha.trans_le hab)).ne' (log_pos ha).ne',mul_sub]

end SignedReflection.Reciprocal.Window
