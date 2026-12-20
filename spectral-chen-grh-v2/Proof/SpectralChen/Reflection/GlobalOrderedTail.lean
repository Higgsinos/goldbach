import SpectralChen.Reflection.GlobalOrderedTransform

/-! An elementary upper bound for the logarithm moments in (T8).
Use the central interval |τ| ≤ 3 and an exactly integrated tail. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Moment
open MeasureTheory Filter Real Set
open scoped Topology

def remainder (a b x : ℝ) := (a*log (x/3) + b*log (x/3)^2) / x^2

def primitive (a b x : ℝ) :=
  -(a*(log (x/3)+1) + b*(log (x/3)^2+2*log (x/3)+2)) / x

theorem derivative (a b : ℝ) (x : ℝ) (hx : x ∈ Ici (3:ℝ)) :
    HasDerivAt (primitive a b) (remainder a b x) x := by
  have h : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hx
  have hl := ((hasDerivAt_id' x).div_const (3:ℝ)).log (by positivity)
  have h₁ := (hl.add_const 1).const_mul a
  have h₂ := (((hl.pow 2).add (hl.const_mul 2)).add_const 2).const_mul b
  unfold primitive
  convert (h₁.add h₂).neg.div (hasDerivAt_id' x) h.ne' using 1
  unfold remainder
  simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

theorem limit (a b : ℝ) : Tendsto (primitive a b) atTop (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun x => log (x/3)^n / x) atTop (𝓝 0) := by
    have hl := (tendsto_pow_log_div_mul_add_atTop 3 0 n (by norm_num)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 3))
    simpa [Function.comp_def,show ∀ x : ℝ, 3 * (x/3) = x from fun x => by ring] using hl
  have h₁ := ((h 1).add (h 0)).const_mul a
  have h₂ := (((h 2).add ((h 1).const_mul 2)).add ((h 0).const_mul 2)).const_mul b
  convert (h₁.add h₂).neg using 1
  · funext x
    unfold primitive
    ring
  simp

def excess (a b : ℝ) := (Ioi (3:ℝ)).indicator (remainder a b)

theorem excess_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (excess a b) ∧ (∫ x, excess a b x) = (a + 2*b)/3 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (derivative a b) (fun x hx => by
    have hl : 0 ≤ log (x/3) := log_nonneg ((one_le_div (by norm_num)).mpr (le_of_lt hx))
    unfold remainder
    positivity) (limit a b)
  refine ⟨hi.integrable_indicator measurableSet_Ioi,?_⟩
  rw [excess,integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (derivative a b) hi (limit a b)]
  norm_num [primitive]
  ring

def core (x : ℝ) := (x^2 + 15/4)⁻¹

theorem core_integral : Integrable core ∧ (∫ x, core x) / (2*π) ≤ 0.259 := by
  let a := √(4/15:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = 4/15 := Real.sq_sqrt (by norm_num)
  have he : core = fun x => (4/15) * (1 + (a*x)^2)⁻¹ := by
    funext x
    rw [core,mul_pow,hsq]
    field_simp
    ring
  rw [he,integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos ha]
  refine ⟨(integrable_inv_one_add_mul_sq ha.ne').const_mul _,?_⟩
  have h : 0.515 ≤ a := by nlinarith
  have hp := pi_pos
  field_simp
  linarith

theorem reflect_integral {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (fun t => f (-t)) ∧ (∫ t, f (-t)) = ∫ t, f t := by
  have hs := h.comp_mul_left' (show (-1:ℝ) ≠ 0 by norm_num)
  have he := Measure.integral_comp_mul_left f (-1)
  simpa using And.intro hs he

end SpectralChen.Intervals.Rows.Ordered.Moment
