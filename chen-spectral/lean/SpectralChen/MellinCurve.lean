import SpectralChen.MellinInverse

/-! # Quadratic primitives by integrating linear endpoints -/

noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real Function

def curve (a s : ℝ) := ∫ b in Ioc 0 a, ramp b s

lemma continuous_line : Continuous line := by unfold line; fun_prop

lemma ramp_mul (a s : ℝ) : ramp a s = Complex.exp (line s*a) * ramp 0 s := by
  simp [ramp,div_eq_mul_inv]

set_option maxHeartbeats 700000 in
lemma ramp_fubini_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (uncurry (fun s b => ramp b s * f s))
      (volume.prod (volume.restrict (Ioc 0 a))) := by
  let g (s : ℝ) := ramp 0 s * f s
  have h : Integrable g := hf
  have hb : Integrable (fun b : ℝ => Real.exp b) (volume.restrict (Ioc 0 a)) :=
    continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : Continuous (fun p : ℝ × ℝ => Complex.exp (line p.1*p.2)) := by
    have := continuous_line
    fun_prop
  have he : uncurry (fun s b => ramp b s * f s) =
      fun p : ℝ × ℝ => Complex.exp (line p.1*p.2) * g p.1 := by
    ext1 p
    exact (congrArg (· * f p.1) (ramp_mul p.2 p.1)).trans (mul_assoc _ _ _)
  rw [he]
  apply (h.norm.mul_prod hb).mono' (hm.aestronglyMeasurable.mul h.aestronglyMeasurable.comp_fst)
  filter_upwards with p
  change ‖Complex.exp (line p.1*p.2) * g p.1‖ ≤ ‖g p.1‖ * Real.exp p.2
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul,mul_comm]

lemma curve_mul_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (fun s => curve a s * f s) := by
  simpa only [uncurry_apply_pair,integral_mul_const,curve] using
    (ramp_fubini_integrable a hf).integral_prod_left

lemma curve_integrable (a : ℝ) : Integrable (curve a) := by
  simpa only [mul_one] using curve_mul_integrable a (f := fun _ => 1)
    (by simpa using ramp_integrable 0)

lemma contour_curve_mul (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    contour (fun s => curve a s * f s) =
      ∫ b in Ioc 0 a, contour (fun s => ramp b s * f s) := by
  have h := integral_integral_swap (ramp_fubini_integrable a hf)
  simp only [integral_mul_const] at h
  unfold contour curve
  rw [h,integral_div]

lemma ramp_inverse_integrable (a x : ℝ) :
    Integrable (fun s => ramp a s * Complex.exp (-(line s)*x)) := by
  have h : (fun s => ramp a s * Complex.exp (-(line s)*x)) = ramp (a-x) := by
    funext s
    rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
      mul_sub,neg_mul,sub_eq_add_neg]
  exact h.symm ▸ ramp_integrable (a-x)

lemma ramp_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (∫ b in Ioc 0 a, max (b-x) 0) = max (a-x) 0 ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le ha]
  have hh : Continuous (fun b : ℝ => max (b-x) 0) := by fun_prop
  rcases le_total a x with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hz : (∫ b in (0:ℝ)..a, max (b-x) 0) = ∫ _b in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [uIcc_of_le ha] at hb
      exact max_eq_right (sub_nonpos.mpr (hb.2.trans h))
    rw [hz]; simp
  rw [max_eq_left (sub_nonneg.mpr h),← intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable 0 x) (hh.intervalIntegrable x a)]
  have h0 : (∫ b in (0:ℝ)..x, max (b-x) 0) = ∫ _b in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hx] at hb
    exact max_eq_right (sub_nonpos.mpr hb.2)
  have h1 : (∫ b in x..a, max (b-x) 0) = ∫ b in x..a, b-x := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le h] at hb
    exact max_eq_left (sub_nonneg.mpr hb.1)
  rw [h0,h1,intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem curve_inverse {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    contour (fun s => curve a s * Complex.exp (-(line s)*x)) =
      ((max (a-x) 0 ^ 2 / 2 : ℝ):ℂ) := by
  rw [contour_curve_mul a (ramp_inverse_integrable 0 x)]
  simp_rw [ramp_inverse]
  rw [integral_complex_ofReal,ramp_integral ha hx]

end SpectralChen.Mellin
