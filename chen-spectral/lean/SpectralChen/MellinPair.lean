import SpectralChen.MellinCurve

/-! # Evaluation of the limiting form on linear and quadratic primitives -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Function

def strip (s b : ℝ) := 1-Complex.exp (-(line s)*b)

theorem inner_ramp_integrable (s b : ℝ) :
    Integrable (fun t => ramp b t * form s t) := by
  have h : (fun t => ramp b t * form s t) =
      fun t => line s * wave (line s) b t := by
    funext t
    rw [ramp,form,wave,add_comm (line t)]
    field_simp [line_ne,line_add_ne]
  rw [h]
  exact (wave_integrable (by rw [line_re]; norm_num) b).const_mul _

theorem inner_ramp (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    contour (fun t => ramp b t * form s t) = strip s b := by
  have h : (fun t => ramp b t * form s t) =
      fun t => line s * wave (line s) b t := by
    funext t
    rw [ramp,form,wave,add_comm (line t)]
    field_simp [line_ne,line_add_ne]
  rw [h,contour_mul,contour_wave (by rw [line_re]; norm_num),response_ne (line_ne s),
    max_eq_left hb,mul_div_cancel₀ _ (line_ne s),strip]

theorem inner_curve (s b : ℝ) :
    contour (fun t => curve b t * form s t) = ∫ x in Ioc 0 b, strip s x := by
  rw [contour_curve_mul b (inner_ramp_integrable s 0)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => inner_ramp s hx.1.le)

def inverse (f : ℝ → ℂ) (x : ℝ) := contour (fun s => f s * Complex.exp (-(line s)*x))

lemma inverse_zero (f : ℝ → ℂ) : inverse f 0 = contour f := by simp [inverse]

lemma inverse_integrable {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s => f s * Complex.exp (-(line s)*x)) := by
  have hm : Continuous (fun s => Complex.exp (-(line s)*x)) := by
    have := continuous_line
    fun_prop
  apply (hf.norm.mul_const (Real.exp (-x))).mono' (hf.1.mul hm.aestronglyMeasurable)
  filter_upwards with s
  change ‖f s * Complex.exp (-(line s)*x)‖ ≤ ‖f s‖ * Real.exp (-x)
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,line_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,neg_one_mul]

lemma strip_integrable {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s => f s * strip s x) := by
  simp only [strip,mul_sub,mul_one]
  exact hf.sub (inverse_integrable hf x)

lemma contour_strip {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    contour (fun s => f s * strip s x) = inverse f 0 - inverse f x := by
  simp only [strip,mul_sub,mul_one]
  rw [contour_sub hf (inverse_integrable hf x),inverse_zero,inverse]

lemma strip_product_integrable {f : ℝ → ℂ} (hf : Integrable f) (b : ℝ) :
    Integrable (uncurry (fun s x => f s * strip s x))
      (volume.prod (volume.restrict (Ioc 0 b))) := by
  have hm : Continuous (fun p : ℝ × ℝ => strip p.1 p.2) := by
    have := continuous_line
    unfold strip
    fun_prop
  have hb : Integrable (fun x : ℝ => 1+Real.exp (-x)) (volume.restrict (Ioc 0 b)) :=
    (show Continuous (fun x : ℝ => 1+Real.exp (-x)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  apply (hf.norm.mul_prod hb).mono' (hf.1.comp_fst.mul hm.aestronglyMeasurable)
  filter_upwards with p
  change ‖f p.1 * strip p.1 p.2‖ ≤ ‖f p.1‖ * (1+Real.exp (-p.2))
  rw [norm_mul,strip]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one,Complex.norm_exp,Complex.mul_re,Complex.neg_re,line_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,neg_one_mul]

structure Pair (f g : ℝ → ℂ) (m : ℂ) : Prop where
  inner : ∀ s, Integrable (fun t => g t * form s t)
  outer : Integrable (fun s => f s * contour (fun t => g t * form s t))
  value : contour (fun s => f s * contour (fun t => g t * form s t)) = m

theorem pair_ramp {f : ℝ → ℂ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b) :
    Pair f (ramp b) (inverse f 0 - inverse f b) where
  inner s := inner_ramp_integrable s b
  outer := by simp_rw [inner_ramp _ hb]; exact strip_integrable hf b
  value := by simp_rw [inner_ramp _ hb]; exact contour_strip hf b

theorem pair_curve {f : ℝ → ℂ} (hf : Integrable f) (b : ℝ) :
    Pair f (curve b) (∫ x in Ioc 0 b, inverse f 0 - inverse f x) where
  inner s := curve_mul_integrable b (inner_ramp_integrable s 0)
  outer := by
    simp_rw [inner_curve,← integral_const_mul]
    exact (strip_product_integrable hf b).integral_prod_left
  value := by
    simp_rw [inner_curve,← integral_const_mul,← contour_strip hf]
    unfold contour
    rw [integral_integral_swap (strip_product_integrable hf b),integral_div]

end SpectralChen.Mellin
