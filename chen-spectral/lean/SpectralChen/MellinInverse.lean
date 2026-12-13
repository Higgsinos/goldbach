import SpectralChen.MellinHalf

/-!
# Exact inverse transforms of linear primitives

Using an exponential extension to the left needs no auxiliary cutoff:
the contour has real part one. All transforms are normalized with one
factor of 1/(2π) per real frequency.
-/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform

def contour (f : ℝ → ℂ) := (∫ s : ℝ, f s) / (2 * (π:ℂ))

lemma contour_rescale (f : ℝ → ℂ) : contour f = ∫ s : ℝ, f (2*π*s) := by
  rw [contour,Measure.integral_comp_mul_left,abs_of_pos (by positivity),Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

lemma contour_mul (c : ℂ) (f : ℝ → ℂ) : contour (fun s => c*f s) = c*contour f := by
  rw [contour,contour,integral_const_mul,mul_div_assoc]

lemma contour_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s-g s) = contour f-contour g := by
  rw [contour,contour,contour,integral_sub hf hg,sub_div]

def wave (z : ℂ) (x s : ℝ) :=
  Complex.exp (line s*x) * ((line s+z)⁻¹ * (line s)⁻¹)

lemma wave_integrable {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) : Integrable (wave z x) := by
  have hc : Continuous line := by unfold line; fun_prop
  have hm : Continuous (wave z x) := by
    unfold wave
    exact (hc.mul continuous_const).cexp.mul
      (((hc.add continuous_const).inv₀ (line_shift_ne hz)).mul (hc.inv₀ line_ne))
  apply ((pole_pair_integrable hz).norm.const_mul (Real.exp x)).mono' hm.aestronglyMeasurable
  filter_upwards with s
  rw [wave,norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul]

theorem contour_wave {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) :
    contour (wave z x) = response z x := by
  have h := (conv_integrable hz).fourierInv_fourier_eq
    (conv_transform_integrable hz) (continuous_conv z).continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,conv_value] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-(x:ℂ)))
  rw [← h,contour_rescale,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [wave,conv_fourier hz,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold line
  push_cast
  ring

def ramp (a s : ℝ) := Complex.exp (line s * a) / (line s)^2

theorem wave_zero (a : ℝ) : wave 0 a = ramp a := by
  funext s
  simp [wave,ramp,div_eq_mul_inv,pow_two]

theorem ramp_integrable (a : ℝ) : Integrable (ramp a) := by
  rw [← wave_zero]
  exact wave_integrable (by simp) a

theorem contour_ramp (a : ℝ) : contour (ramp a) = (max a 0 : ℝ) := by
  rw [← wave_zero,contour_wave (by simp),response_zero]

theorem ramp_inverse (a x : ℝ) :
    contour (fun s => ramp a s * Complex.exp (-(line s)*x)) = (max (a-x) 0 : ℝ) := by
  rw [← contour_ramp]
  congr 1
  funext s
  rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
    mul_sub,neg_mul,sub_eq_add_neg]

def joint (a b s t : ℝ) := ramp a s * ramp b t * form s t

lemma joint_wave (a b s : ℝ) :
    joint a b s = fun t => Complex.exp (line s*a)/line s * wave (line s) b t := by
  funext t
  rw [joint,ramp,ramp,form,wave,add_comm (line t)]
  field_simp [line_ne,line_add_ne]

lemma joint_integrable (a b s : ℝ) : Integrable (joint a b s) := by
  rw [joint_wave]
  exact (wave_integrable (by rw [line_re]; norm_num) b).const_mul _

theorem contour_joint (a b s : ℝ) (hb : 0 ≤ b) :
    contour (joint a b s) = ramp a s - ramp (a-b) s := by
  rw [joint_wave,contour_mul,contour_wave (by rw [line_re]; norm_num),
    response_ne (line_ne s),max_eq_left hb,ramp,ramp,Complex.ofReal_sub,mul_sub,
    sub_eq_add_neg (line s * a),Complex.exp_add,neg_mul]
  field_simp [line_ne]

/-- The inner product of the indicators of [0,a] and [0,b]. -/
theorem ramp_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contour (fun s => contour (joint a b s)) = (min a b : ℝ) := by
  simp_rw [contour_joint _ _ _ hb]
  rw [contour_sub (ramp_integrable a) (ramp_integrable (a-b)),
    contour_ramp,contour_ramp,max_eq_left ha,← Complex.ofReal_sub]
  congr 1
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]

end SpectralChen.Mellin
