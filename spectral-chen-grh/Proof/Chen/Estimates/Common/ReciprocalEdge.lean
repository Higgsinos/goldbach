import Chen.Estimates.Common.ReciprocalRamp

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered MeasureTheory Finset
open scoped ArithmeticFunction
set_option maxHeartbeats 1300000

variable (d : Cell) {m X A : ℝ}

def knee (A X : ℝ) := min X (65*exp A/64)

lemma knee_spec (hX : exp A ≤ X) : exp A ≤ knee A X ∧ knee A X ≤ X ∧ knee A X ≤ 65*exp A/64 :=
  ⟨le_min hX (by linarith only [exp_pos A]),min_le_left _ _,min_le_right _ _⟩

lemma edge_bound (g : GRH) (hx : Good d A X X) (hm : m = knee A X) :
    edge (T d (exp A) X) (DT d (exp A) X) m -
    edge (T d (exp A) X) (DT d (exp A) X) (exp A) +
    edge (F d X) (D d X) X - edge (F d X) (D d X) m ≤
    (2*65*(4/27)+1.1)*budget A X := by
  have ha := exp_pos A
  have hX := hx.ltX
  have hg : Good d A X (exp A) := ⟨hx.left,hx.cap,le_rfl,hx.time⟩
  have h₁ := le_trans (le_abs_self _) (edge_F d g hg (by linarith only [ha]))
  have h₂ := edge_D d g hx
  have h₃ := abs_le.mp h₂
  have hb := budget_pos hx.gtA hX
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx.time
  rw [←hm] at ham hmX hm'
  have he : ramp (exp A) (exp A) = 0 := by simp [ramp]
  unfold edge T DT
  rw [he,F_zero d hX]
  rcases le_total X (65*exp A/64) with hl|hl
  · rw [knee,min_eq_left hl] at hm
    subst m
    rw [F_zero d hX]
    obtain ⟨hr,hr'⟩ := ramp_range ha hx.time hl
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃.1 hr,
      mul_le_mul_of_nonneg_right hr' hb.le,hb]
  · have hs : ramp (exp A) m = 1 := by
      rw [ramp,hm,knee,min_eq_right hl]
      field_simp
      ring
    rw [hs]
    have h₄ := abs_le.mp (edge_F d g (show Good d A X m from ⟨hx.left,hx.cap,ham,hmX⟩) hm')
    linarith only [h₁,h₃.1,h₄.1]

lemma area_bound (hA : 0 < A) (hX : exp A ≤ X) (hm : m = knee A X) :
    (m-exp A)*(0.0521*(148/A)/√(exp A)) + (X-m)*(0.0521*(2.5/A)/√m) ≤
      (148/64+2.5)*budget A X := by
  have ha := exp_pos A
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hX
  rw [←hm] at ham hmX hm'
  have hh := ha.trans_le ham
  have h : 0.0521*(2.5/A)/√m ≤ 0.0521*(2.5/A)/√(exp A) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt ham)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hmX)))
  unfold budget
  field_simp
  linarith only [hm',hh,hX]

lemma weighted_bound (g : GRH) (hx : Good d A X X) (hm : m = knee A X) :
    (∑ n ∈ Ioc ⌊exp A⌋₊ ⌊m⌋₊, T d (exp A) X n * Λ n) +
    (∑ n ∈ Ioc ⌊m⌋₊ ⌊X⌋₊, F d X n * Λ n) ≤
    (∫ t in Set.Ioc (exp A) X, F d X t) + 1.32*X/(A*√(exp A)) := by
  have ha := exp_pos A
  have hA := hx.gtA
  have hX := hx.ltX
  have ha' := one_lt_exp_iff.mpr hA
  obtain ⟨ham,hmX,hm'⟩ := knee_spec hx.time
  rw [←hm] at ham hmX hm'
  have hh := ha'.trans_le ham
  have hw : Smooth (exp A) m _ _ _ := ramp_smooth d hX ha'
  have h₁ := estimate g (by positivity : 0 ≤ 148/A) ha' (by rw [log_exp]; exact hx.left) ham hw
    (fun t ht => ramp_cap d ⟨hx.left,hx.cap,ht.1,ht.2.trans hmX⟩ (ht.2.trans hm'))
  have hv : Smooth m X _ _ _ := smoothF d hX hh
  have h₂ := estimate g (by positivity : 0 ≤ 2.5/A) hh
    (hx.left.trans ((le_log_iff_exp_le (ha.trans_le ham)).mpr ham)) hmX hv
    (fun t ht => H_cap d ⟨hx.left,hx.cap,ham.trans ht.1,ht.2⟩)
  have hu : Smooth (exp A) m _ _ _ := smoothF d hX ha'
  have hi : (∫ t in Set.Ioc (exp A) m, T d (exp A) X t) ≤
      (∫ t in Set.Ioc (exp A) m, F d X t) := by
    apply setIntegral_mono_on (hw.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hu.base.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    exact mul_le_of_le_one_left (F_cap d ⟨hx.left,hx.cap,ht.1.le,ht.2.trans hmX⟩).1
      (ramp_range ha ht.1.le (ht.2.trans hm')).2
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hu.base.intervalIntegrable_of_Icc ham) (hv.base.intervalIntegrable_of_Icc hmX)
  rw [intervalIntegral.integral_of_le ham,intervalIntegral.integral_of_le hmX,
    intervalIntegral.integral_of_le hx.time] at hj
  have hb : (2*65*(4/27)+1.1+148/64+2.5)*budget A X ≤ 1.32*X/(A*√(exp A)) := by
    unfold budget
    field_simp
    norm_num
  linarith only [h₁,h₂,hi,hj,edge_bound d g hx hm,area_bound hA hx.time hm,hb]

end SignedReflection.Reciprocal.Window
