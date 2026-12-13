import SpectralChen.MellinPair

/-! # Gram matrix of linear and quadratic primitives -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set

lemma contour_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s + g s) = contour f + contour g := by
  rw [contour,contour,contour,integral_add hf hg,add_div]

namespace Pair
variable {f g h : ℝ → ℂ} {x y : ℂ}

theorem add_left (hf : Pair f h x) (hg : Pair g h y) :
    Pair (fun s => f s + g s) h (x+y) where
  inner := hf.inner
  outer := by simp only [add_mul]; exact hf.outer.add hg.outer
  value := by simp only [add_mul]; rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem add_right (hf : Pair h f x) (hg : Pair h g y) :
    Pair h (fun s => f s + g s) (x+y) where
  inner s := by simp only [add_mul]; exact (hf.inner s).add (hg.inner s)
  outer := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    exact hf.outer.add hg.outer
  value := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem scale_left (hf : Pair f g x) (c : ℂ) :
    Pair (fun s => c * f s) g (c*x) where
  inner := hf.inner
  outer := by simp only [mul_assoc]; exact hf.outer.const_mul _
  value := by simp only [mul_assoc]; rw [contour_mul,hf.value]

theorem scale_right (hf : Pair f g x) (c : ℂ) :
    Pair f (fun s => c * g s) (c*x) where
  inner s := by simp only [mul_assoc]; exact (hf.inner s).const_mul _
  outer := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; exact hf.outer.const_mul _
  value := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; rw [contour_mul,hf.value]

theorem eval (hf : Pair f g x) :
    contour (fun s => contour (fun t => f s*g t*form s t)) = x := by
  simp_rw [mul_assoc,contour_mul]
  exact hf.value

end Pair

theorem rr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    Pair (ramp a) (ramp b) a := by
  have h := pair_ramp (ramp_integrable a) hb
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left ha,
    max_eq_right (sub_nonpos.mpr hab),Complex.ofReal_zero,sub_zero] at h
  exact h

theorem cr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    Pair (curve a) (ramp b) ((a*b-b^2/2 : ℝ):ℂ) := by
  have h := pair_ramp (curve_integrable a) hb
  rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hb,sub_zero,
    max_eq_left ha,max_eq_left (sub_nonneg.mpr hab),← Complex.ofReal_sub] at h
  rwa [show a*b-b^2/2 = a^2/2-(a-b)^2/2 by ring]

lemma integral_max_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc 0 b, max (a-x) 0) = a^2/2 := by
  have hh : Continuous (fun x : ℝ => max (a-x) 0) := by fun_prop
  rw [← intervalIntegral.integral_of_le (ha.trans hab),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable 0 a)
      (hh.intervalIntegrable a b)]
  have h0 : (∫ x in (0:ℝ)..a, max (a-x) 0) = ∫ x in (0:ℝ)..a, a-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact max_eq_left (sub_nonneg.mpr hx.2)
  have h1 : (∫ x in a..b, max (a-x) 0) = ∫ _x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact max_eq_right (sub_nonpos.mpr hx.1)
  rw [h0,h1,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem rc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Pair (ramp a) (curve b) ((a*b-a^2/2 : ℝ):ℂ) := by
  have h := pair_curve (ramp_integrable a) b
  have hi : Integrable (fun x : ℝ => max (a-x) 0) (volume.restrict (Ioc 0 b)) :=
    (show Continuous (fun x : ℝ => max (a-x) 0) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp only [inverse,ramp_inverse,sub_zero,max_eq_left ha,← Complex.ofReal_sub] at h
  rw [integral_complex_ofReal,integral_sub (integrable_const _) hi,integral_max_sub ha hab,
    setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
      (by linarith : 0 ≤ b-0),smul_eq_mul,sub_zero,mul_comm b] at h
  exact h

theorem cc {a : ℝ} (ha : 0 ≤ a) : Pair (curve a) (curve a) ((a^3/3 : ℝ):ℂ) := by
  have h := pair_curve (curve_integrable a) a
  have he : (∫ x in Ioc 0 a, inverse (curve a) 0 - inverse (curve a) x) =
      ∫ x in Ioc 0 a, ((a*x-x^2/2:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change inverse (curve a) 0 - inverse (curve a) x = ((a*x-x^2/2:ℝ):ℂ)
    rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hx.1.le,sub_zero,
      max_eq_left ha,max_eq_left (sub_nonneg.mpr hx.2),← Complex.ofReal_sub]
    congr 1
    ring
  rw [he,integral_complex_ofReal,← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_id,integral_pow] at h
  convert h using 2
  norm_num
  ring

end SpectralChen.Mellin
