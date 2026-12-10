import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The continuous interpolation, exponential Markov bound, and polynomial
comparison used after the finite block-moment computations. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace GaussianLinnik

theorem weighted_variance_nonneg {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, p i * a i) ^ 2 ≤ ∑ i, p i * (a i) ^ 2 := by
  let m := ∑ i, p i * a i
  have h : 0 ≤ ∑ i, p i * (a i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have heq : (∑ i, p i * (a i - m) ^ 2) = (∑ i, p i * (a i) ^ 2) - m ^ 2 := by
    calc
      _ = ∑ i, (p i * (a i) ^ 2 - (2 * m) * (p i * a i) + m ^ 2 * p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, p i * (a i) ^ 2) - m ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
        change (∑ i, p i * (a i) ^ 2) - 2 * m * m + m ^ 2 * 1 =
          (∑ i, p i * (a i) ^ 2) - m ^ 2
        ring
  rw [heq] at h
  exact sub_nonneg.mp h

theorem weighted_curvature {ι : Type*} [Fintype ι] (p a b : ι → ℝ) {C : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hb : ∀ i, -C ≤ b i) :
    -C ≤ (∑ i, p i * (b i + (a i)^2)) - (∑ i, p i * a i)^2 := by
  have hmean : -C ≤ ∑ i, p i * b i := calc
    -C = ∑ i, p i * (-C) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, p i * b i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp i)
  have hv := weighted_variance_nonneg p a hp hs
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

noncomputable def logMoment {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (f i x))

private theorem hasDerivAt_logMoment {ι : Type*} [Fintype ι] [Nonempty ι]
    {f d : ι → ℝ → ℝ} (hd : ∀ i x, HasDerivAt (f i) (d i x) x) (x : ℝ) :
    HasDerivAt (logMoment f)
      ((∑ i, Real.exp (f i x) * d i x) / ∑ i, Real.exp (f i x)) x :=
  (HasDerivAt.fun_sum (fun i _ => (hd i x).exp)).log
    (Finset.sum_pos (fun i _ => Real.exp_pos (f i x)) Finset.univ_nonempty).ne'

/-- Lower curvature of the logarithm of a sum of exponentials. The same
second derivative applies to the logarithm of the normalized average. -/
theorem logMoment_curvature {ι : Type*} [Fintype ι] [Nonempty ι]
    (f d dd : ι → ℝ → ℝ) {C : ℝ}
    (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x)
    (hb : ∀ i x, -C ≤ dd i x) (x : ℝ) :
    -C ≤ deriv (deriv (logMoment f)) x := by
  let A : ℝ → ℝ := fun y => ∑ i, Real.exp (f i y)
  let B : ℝ → ℝ := fun y => ∑ i, Real.exp (f i y) * d i y
  let D : ℝ → ℝ := fun y => ∑ i, Real.exp (f i y) * (dd i y + (d i y)^2)
  have hApos (y : ℝ) : 0 < A y :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hA (y : ℝ) : HasDerivAt A (B y) y := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hd i y).exp
  have hB (y : ℝ) : HasDerivAt B (D y) y := by
    apply HasDerivAt.fun_sum
    intro i _
    convert ((hd i y).exp.mul (hdd i y)) using 1
    ring
  have hderiv : deriv (logMoment f) = B / A :=
    funext fun y => (hasDerivAt_logMoment hd y).deriv
  rw [hderiv, ((hB x).div (hA x) (hApos x).ne').deriv]
  let p : ι → ℝ := fun i => Real.exp (f i x) / A x
  have hp : ∀ i, 0 ≤ p i := fun _ => div_nonneg (Real.exp_nonneg _) (hApos x).le
  have hs : ∑ i, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hApos x).ne'
  have hv := weighted_curvature p (fun i => d i x) (fun i => dd i x) hp hs (fun i => hb i x)
  simp only [p, div_mul_eq_mul_div] at hv
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hv
  change -C ≤ (D x * (A x)⁻¹) - (B x * (A x)⁻¹)^2 at hv
  refine hv.trans_eq ?_
  field_simp [(hApos x).ne']

/-- Taylor's lower bound along the displacement from a stationary point to
the chosen nearby grid endpoint. -/
theorem stationary_grid_lower {f g : ℝ → ℝ} {C s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Differentiable ℝ g)
    (hcurv : ∀ t, -C ≤ deriv g t) (h0 : g 0 = 0) (hs : 0 ≤ s) :
    f 0 ≤ f s + C * s^2 / 2 := by
  have hshift (x : ℝ) : HasDerivAt (fun t : ℝ => g t + C*t) (deriv g x + C) x := by
    have hlinear : HasDerivAt (fun t : ℝ => C*t) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    simpa only [Pi.add_def] using (hg x).hasDerivAt.add hlinear
  have hmono : Monotone (fun t : ℝ => g t + C*t) := by
    apply monotone_of_deriv_nonneg (fun x => (hshift x).differentiableAt)
    intro x
    rw [(hshift x).deriv]
    linarith [hcurv x]
  have hquad (x : ℝ) :
      HasDerivAt (fun t : ℝ => f t + C*t^2/2) (g x + C*x) x := by
    have hpoly : HasDerivAt (fun t : ℝ => C*t^2/2) (C*x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul C).div_const 2 using 1
      · simp
      · norm_num [id]
        ring
    simpa only [Pi.add_def] using (hf x).add hpoly
  have hmono₂ : MonotoneOn (fun t : ℝ => f t + C*t^2/2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hquad x).continuousAt.continuousWithinAt)
      (fun x _ => (hquad x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    simpa [h0, (hquad x).deriv] using hmono hx'
  simpa using hmono₂ (show (0 : ℝ) ∈ Set.Ici 0 by simp) hs hs

theorem logMoment_at_grid {ι : Type*} [Fintype ι] [Nonempty ι]
    (f d dd : ι → ℝ → ℝ) {C s : ℝ}
    (hd : ∀ i x, HasDerivAt (f i) (d i x) x)
    (hdd : ∀ i x, HasDerivAt (d i) (dd i x) x)
    (hb : ∀ i x, -C ≤ dd i x) (h0 : deriv (logMoment f) 0 = 0) (hs : 0 ≤ s) :
    logMoment f 0 ≤ logMoment f s + C * s^2 / 2 := by
  have h₂ := logMoment_curvature f d dd hd hdd hb
  have hFirst : deriv (logMoment f) = fun y =>
      (∑ i, Real.exp (f i y) * d i y) / ∑ i, Real.exp (f i y) :=
    funext fun y => (hasDerivAt_logMoment hd y).deriv
  have hg : Differentiable ℝ (deriv (logMoment f)) := by
    rw [hFirst]
    intro x
    have hpos : 0 < ∑ i, Real.exp (f i x) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    have hA : HasDerivAt (fun y : ℝ => ∑ i, Real.exp (f i y))
        (∑ i, Real.exp (f i x) * d i x) x :=
      HasDerivAt.fun_sum fun i _ => (hd i x).exp
    have hB : HasDerivAt (fun y : ℝ => ∑ i, Real.exp (f i y) * d i y)
        (∑ i, ((Real.exp (f i x) * d i x) * d i x + Real.exp (f i x) * dd i x)) x :=
      HasDerivAt.fun_sum fun i _ => (hd i x).exp.mul (hdd i x)
    exact (hB.div hA hpos.ne').differentiableAt
  have hf : ∀ x, HasDerivAt (logMoment f) (deriv (logMoment f) x) x := by
    intro x
    exact (hasDerivAt_logMoment hd x).differentiableAt.hasDerivAt
  exact stationary_grid_lower hf hg h₂ h0 hs

/-- The exponential Markov inequality for a projected, real-valued power sum. -/
theorem exponential_projection_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf : Measurable f) {t a : ℝ} (ht : 0 < t) :
    μ {x | a < f x} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * f x)) ∂μ) /
        ENNReal.ofReal (Real.exp (t * a)) := by
  refine (measure_mono (fun x hx => ?_)).trans
    (meas_ge_le_lintegral_div
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hf)).ennreal_ofReal.aemeasurable)
      (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_of_lt hx) ht.le))

theorem signed_polynomial_sq (w : ℂ) (c : ℝ) :
    ‖w^3 * (w^2 - (c : ℂ))‖^2 =
      (‖w‖^2)^3 * ((‖w‖^2 - c)^2 + 4*c*w.im^2) := by
  have h : ‖w^2 - (c : ℂ)‖^2 = (‖w‖^2 - c)^2 + 4*c*w.im^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  rw [norm_mul, norm_pow, mul_pow, h]
  ring

theorem signed_polynomial_domination {w : ℂ} {c rate : ℝ}
    (h : ‖w^3 * (w^2 - (c : ℂ))‖ ≤ rate) :
    ‖w^7 - (c : ℂ) * w^5‖ ≤ rate * ‖w‖^2 := by
  rw [show w^7 - (c : ℂ) * w^5 = (w^3 * (w^2 - (c : ℂ))) * w^2 by ring,
    norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end GaussianLinnik
