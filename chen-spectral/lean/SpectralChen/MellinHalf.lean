import SpectralChen.MellinLimit
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier transforms for the Mellin inversion

The convolution of two one-sided exponentials has integrable Fourier
transform. The repeated pole gives the primitive of a step, and a
distinct second pole gives the inner frequency integral.
-/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform Convolution

def half (z : ℂ) : ℝ → ℂ := (Ioi (0:ℝ)).indicator
  (fun x => Complex.exp ((-(1+z))*x))

def conv (z : ℂ) := half z ⋆[ContinuousLinearMap.mul ℂ ℂ] half 0

def response (z : ℂ) (x : ℝ) :=
  ∫ t in (0:ℝ)..max x 0, Complex.exp (-z*t)

lemma response_zero (x : ℝ) : response 0 x = (max x 0 : ℝ) := by
  simp [response]

lemma response_ne {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    response z x = (1-Complex.exp (-z*(max x 0 : ℝ)))/z := by
  rw [response,integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring

lemma continuous_response (z : ℂ) : Continuous (response z) := by
  by_cases hz : z = 0
  · subst z
    simp_rw [show response 0 = fun x => ((max x 0 : ℝ):ℂ) from funext response_zero]
    fun_prop
  · rw [show response z = _ from funext (response_ne hz)]
    fun_prop

lemma conv_value (z : ℂ) (x : ℝ) : conv z x = Complex.exp (-x:ℂ) * response z x := by
  rw [conv,convolution_def,response,intervalIntegral.integral_of_le (le_max_right _ _),
    integral_Ioc_eq_integral_Ioo,← integral_const_mul,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.mul_apply',half,indicator,Ioi,mem_ofPred_eq,mem_Ioo]
  by_cases ht : 0 < t
  · by_cases hx : t < x
    · simp only [ht,sub_pos.mpr hx,lt_max_of_lt_left hx,and_self,ite_true,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hm : ¬ t < max x 0 := not_lt.mpr (max_le (not_lt.mp hx) ht.le)
      simp [ht,hm,sub_pos,hx]
  · simp [ht]

lemma continuous_conv (z : ℂ) : Continuous (conv z) := by
  rw [show conv z = _ from funext (conv_value z)]
  have := continuous_response z
  fun_prop

lemma half_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (half z) := by
  rw [half,integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) _

lemma conv_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (conv z) :=
  (half_integrable hz).integrable_convolution _ (half_integrable (by simp))

lemma line_re (s : ℝ) : (line s).re = 1 := by simp [line]
lemma line_im (s : ℝ) : (line s).im = s := by simp [line]

lemma half_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (half z) s = (line (2*π*s)+z)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hn : (-(line (2*π*s)+z)).re < 0 := by
    rw [Complex.neg_re,Complex.add_re,line_re]; linarith
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (-(line (2*π*s)+z)*x) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 < x
      · simp only [half,indicator_of_mem (show x ∈ Ioi 0 from hx),smul_eq_mul,
          ← Complex.exp_add,line]
        congr 1
        push_cast
        ring
      · simp [half,indicator,hx]
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
        neg_div_neg_eq,one_div]

lemma conv_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (conv z) s = (line (2*π*s)+z)⁻¹ * (line (2*π*s))⁻¹ := by
  have h₀ : 0 ≤ (0:ℂ).re := by simp
  rw [conv,Real.fourier_mul_convolution_eq (half_integrable hz) (half_integrable h₀),
    half_fourier hz,half_fourier h₀,add_zero]


lemma inv_sq_shift {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    ‖(line s+z)⁻¹‖^2 ≤ (1+(s+z.im)^2)⁻¹ := by
  rw [norm_inv,inv_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,line_re,line_im]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma line_shift_ne {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) : line s+z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [Complex.add_re,line_re,Complex.zero_re] at hr
  linarith

lemma pole_pair_integrable {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
  have hm : Continuous (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
    have h : Continuous line := by unfold line; fun_prop
    exact ((h.add continuous_const).inv₀ (line_shift_ne hz)).mul (h.inv₀ line_ne)
  refine ((integrable_inv_one_add_sq.comp_add_right z.im).add integrable_inv_one_add_sq).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_mul]
  have h := inv_sq_shift hz s
  have h' : ‖(line s)⁻¹‖^2 ≤ (1+s^2)⁻¹ := by
    simpa using inv_sq_shift (z := 0) (by simp) s
  change _ ≤ (1+(s+z.im)^2)⁻¹+(1+s^2)⁻¹
  nlinarith [sq_nonneg (‖(line s+z)⁻¹‖-‖(line s)⁻¹‖)]

lemma conv_transform_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (𝓕 (conv z)) := by
  rw [show 𝓕 (conv z) = _ from funext (conv_fourier hz)]
  exact (pole_pair_integrable hz).comp_mul_left' (by positivity : 2*π ≠ 0)

end SpectralChen.Mellin
