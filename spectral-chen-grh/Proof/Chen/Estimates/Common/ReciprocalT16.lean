import Chen.Estimates.Common.ReciprocalMoment

/-! Shifted one-dimensional bound (T16), via a tangent with a nonpositive
integrated correction. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1500000
variable (d : Cell) {A v x : ℝ}

lemma K_max (A v : ℝ) : K A v = K A (max 0 v) := by
  rcases le_total 0 v with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,K_zero]
  rcases h.eq_or_lt with h|h
  · rw [h,K_zero]
  rw [K,ite_eq_right (not_le.mpr h)]

lemma W_lower (hb : 106 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (1-25/(12*106))*base x ≤ d.W x := by
  have h₀ : 0 ≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
  have h₁ : Cell.correction x ≤ 25/12 := by
    unfold Cell.correction
    linarith only [hx.2,pow_le_one₀ hx.1.le hx.2 (n:=2),
      pow_le_one₀ hx.1.le hx.2 (n:=3),pow_le_one₀ hx.1.le hx.2 (n:=4)]
  rw [Cell.W,Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩,mul_comm]
  apply mul_le_mul_of_nonneg_left _ h₀
  rw [sub_le_sub_iff_left,div_le_iff₀ d.bpos]
  linarith

lemma penalty_bound (hb : 106 ≤ d.b) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * (0.7-minor (1-x)) ≤ penalty x := by
  have h₁ : d.W x ≤ base x := by
    have h := (d.W_bounds x).2
    rw [Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩] at h
    exact h
  have h₂ := mul_le_mul_of_nonneg_right (W_lower d hb hx)
    (minor_range (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1.le)).1
  unfold penalty
  linarith only [h₁,h₂]

lemma shifted (hb : 106 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    d.W x * K A (v+log x) ≤
      d.W x * K A (k v) + (slope A (k v)*coeff v) * penalty x := by
  obtain ⟨hk,hk'⟩ := k_bounds hv
  have hs := slope_pos hA hk (hk'.trans hv')
  have h₁ := (coeff_bounds hv).1
  have hw := (d.W_bounds x).1
  have hu : max 0 (v+log x) - k v ≤ coeff v * (0.7-minor (1-x)) := by
    rw [k_eq]
    linarith only [argument_bound hv hx.1 hx.2]
  rw [K_max A (v+log x)]
  have h₂ := tangent hA hk (hk'.trans hv') (le_max_left 0 (v+log x))
  have h₃ := mul_le_mul_of_nonneg_left (penalty_bound d hb hx) (mul_nonneg hs h₁)
  linarith only [mul_le_mul_of_nonneg_left h₂ hw,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hw hs),h₃]

theorem t16 (hb : 106 ≤ d.b) (hA : 0 < A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    I d A v ≤ (1-0.7/d.b)/6 * K A (k v) := by
  have h₁ := int_unit (show Continuous (fun x => d.W x * K A (k v)) from
    (continuous_W d).mul continuous_const)
  have h₂ := int_unit (show Continuous (fun x => slope A (k v)*coeff v * penalty x) from
    continuous_const.mul penalty_cont)
  let rhs := fun x => d.W x*K A (k v) + slope A (k v)*coeff v * penalty x
  have hi : I d A v ≤ ∫ x in Set.Ioc (0:ℝ) 1, rhs x := by
    refine integral_mono_of_nonneg ?_ (h₁.add h₂) ?_
    · filter_upwards with x
      exact mul_nonneg (d.W_bounds _).1 (K_pos hA _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact shifted d hb hA hv hv' hx
  unfold rhs at hi
  rw [integral_add h₁ h₂,integral_mul_const,integral_const_mul] at hi
  have hs := slope_pos hA (k_bounds hv).1 ((k_bounds hv).2.trans hv')
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (coeff_bounds hv).1) penalty_mean
  linarith only [hi,he,mul_le_mul_of_nonneg_right (avg_W d) (K_pos hA (k v))]

end SignedReflection.Reciprocal.Window
