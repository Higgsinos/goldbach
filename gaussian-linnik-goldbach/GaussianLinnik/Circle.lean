import GaussianLinnik.Deviations
import GaussianLinnik.Fourier
import GaussianLinnik.Region
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A common major/minor integral comparison, instantiated for the unsigned
six-power count and the signed seven-power count. -/

open MeasureTheory
open scoped ComplexConjugate

namespace GaussianLinnik

noncomputable section

/-- Analytic inputs at one scale. The exceptional integral is signed, so
the full dyadic block can be included in it. -/
structure ArcBounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f q : α → ℝ) (main mass loss : ℝ) where
  major : Set α
  exceptional : Set α
  scale : ℝ
  scale_pos : 0 < scale
  major_measurable : MeasurableSet major
  exceptional_measurable : MeasurableSet exceptional
  major_lower : main * scale ≤ ∫ x in major, f x ∂μ
  minor_moment : (∫ x in majorᶜ, q x ∂μ) ≤ mass * scale
  exceptional_lower : -(loss * scale) ≤ ∫ x in majorᶜ ∩ exceptional, f x ∂μ

theorem arc_lower {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f q : α → ℝ} {main mass loss rate : ℝ}
    (bounds : ArcBounds μ f q main mass loss) (hf : Integrable f μ)
    (hq : Integrable q μ) (hq0 : ∀ x, 0 ≤ q x) (hr : 0 ≤ rate)
    (hsmall : ∀ x ∈ bounds.majorᶜ \ bounds.exceptional, - (rate * q x) ≤ f x) :
    (main - rate * mass - loss) * bounds.scale ≤ ∫ x, f x ∂μ := by
  have hpart : (∫ x in bounds.majorᶜ \ bounds.exceptional, q x ∂μ) ≤
      ∫ x in bounds.majorᶜ, q x ∂μ :=
    setIntegral_mono_set hq.integrableOn (Filter.Eventually.of_forall hq0)
      (Filter.Eventually.of_forall fun _ hx => Set.sdiff_subset hx)
  have hgood : -(rate * (∫ x in bounds.majorᶜ \ bounds.exceptional, q x ∂μ)) ≤
      ∫ x in bounds.majorᶜ \ bounds.exceptional, f x ∂μ := by
    rw [← neg_mul, ← integral_const_mul]
    exact setIntegral_mono_on (hq.const_mul _).integrableOn hf.integrableOn
      (bounds.major_measurable.compl.diff bounds.exceptional_measurable) (by simpa using hsmall)
  have hmajor := bounds.major_lower
  have hmoment := mul_le_mul_of_nonneg_left (hpart.trans bounds.minor_moment) hr
  have hexception := bounds.exceptional_lower
  have hsplit := integral_inter_add_sdiff bounds.exceptional_measurable
    (hf.integrableOn (s := bounds.majorᶜ))
  rw [← integral_add_compl bounds.major_measurable hf,
    ← hsplit]
  nlinarith

def primeDensity (primes : Finset GaussianInt) (a : GaussianInt → ℝ) : Torus → ℝ :=
  fun α => ‖primeSum primes a α‖^2

def powerMoment (primes : Finset GaussianInt) (a : GaussianInt → ℝ) (b L : ℕ) : Torus → ℝ :=
  fun α => primeDensity primes a α * ‖powerAverage b L α‖^2

def arcIntegrand (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (P : Torus → ℂ) (z : GaussianInt) : Torus → ℝ :=
  fun α => primeDensity primes a α * (P α * character (-z) α).re

private theorem continuous_primeSum (primes : Finset GaussianInt) (a : GaussianInt → ℝ) :
    Continuous (primeSum primes a) :=
  continuous_finsetSum _ (fun p _ => continuous_const.mul (continuous_character p))

private theorem continuous_powerAverage (b L : ℕ) : Continuous (powerAverage b L) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_character (varpi ^ (b+1+j.val))))

private theorem continuous_primeDensity (primes : Finset GaussianInt) (a : GaussianInt → ℝ) :
    Continuous (primeDensity primes a) :=
  (continuous_primeSum primes a).norm.pow 2

private theorem powerMoment_integrable (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (b L : ℕ) : Integrable (powerMoment primes a b L) torusHaar :=
  ((continuous_primeDensity primes a).mul ((continuous_powerAverage b L).norm.pow 2))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem arcIntegrand_integrable (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    {P : Torus → ℂ} (hP : Continuous P) (z : GaussianInt) :
    Integrable (arcIntegrand primes a P z) torusHaar :=
  ((continuous_primeDensity primes a).mul
    (Complex.continuous_re.comp (hP.mul (continuous_character (-z)))))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem arcIntegrand_abs_le (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (P : Torus → ℂ) (z : GaussianInt) (α : Torus) :
    |arcIntegrand primes a P z α| ≤ primeDensity primes a α * ‖P α‖ := by
  have hg : ‖character (-z) α‖ = 1 := by
    simp only [character, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  rw [arcIntegrand, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hg, mul_one])) (sq_nonneg _)

theorem fourierCount_eq_integral (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (b L : ℕ) (z : GaussianInt) (k : ℕ) :
    fourierCount primes a b L z k =
      ∫ α, arcIntegrand primes a (fun x => powerAverage b L x ^ k) z α ∂torusHaar := by
  have hS := continuous_primeSum primes a
  have hW := continuous_powerAverage b L
  let F : Torus → ℂ := fun α => primeSum primes a α * conj (primeSum primes a α) *
    powerAverage b L α ^ k * character (-z) α
  have hF : Integrable F torusHaar :=
    ((hS.mul (Complex.continuous_conj.comp hS)).mul (hW.pow k) |>.mul (continuous_character (-z)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold fourierCount
  change (∫ α, F α ∂torusHaar).re = _
  calc
    _ = ∫ α, (F α).re ∂torusHaar := (integral_re hF).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro α
      dsimp only [F, arcIntegrand, primeDensity]
      rw [Complex.mul_conj', mul_assoc]
      simp [Complex.mul_re, ← Complex.ofReal_pow]

theorem signedCount_eq_integral (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (b L : ℕ) (z : GaussianInt) (c : ℝ) :
    fourierCount primes a b L z 7 - c * fourierCount primes a b L z 5 =
      ∫ α, arcIntegrand primes a
        (fun x => powerAverage b L x ^ 7 - (c : ℂ) * powerAverage b L x ^ 5) z α ∂torusHaar := by
  rw [fourierCount_eq_integral, fourierCount_eq_integral, ← integral_const_mul, ← integral_sub]
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro α
    simp only [arcIntegrand, sub_mul, Complex.sub_re, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · exact arcIntegrand_integrable _ _ ((continuous_powerAverage b L).pow 7) _
  · exact (arcIntegrand_integrable _ _ ((continuous_powerAverage b L).pow 5) _).const_mul c

/-- The analytic input used here is the major lower bound, minor
quadratic bound, and exceptional bound, as in the six-power proof. -/
theorem six_of_arc_bounds {z : GaussianInt} {b L : ℕ}
    (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (hp : ∀ p ∈ primes, Prime p)
    (bounds : ArcBounds torusHaar
      (arcIntegrand primes a (fun x => powerAverage b L x ^ 6) z)
      (powerMoment primes a b L) (1118/1000) (46185/10000) (1/100000))
    (hsmall : ∀ α ∈ bounds.majorᶜ \ bounds.exceptional, ‖powerAverage b L α‖ ≤ 7/10) :
    RepresentsExactly z 6 := by
  apply representsExactly_of_fourierCount_pos hp (a := a) (b := b) (L := L)
  rw [fourierCount_eq_integral]
  have h := arc_lower bounds
    (arcIntegrand_integrable _ _ ((continuous_powerAverage b L).pow 6) z)
    (powerMoment_integrable _ _ b L) (fun _ => by unfold powerMoment primeDensity; positivity)
    (show 0 ≤ (7/10 : ℝ)^4 by positivity) (fun α hα => ?_)
  · exact (mul_pos (by norm_num) bounds.scale_pos).trans_le h
  · have hw : ‖powerAverage b L α‖^4 ≤ (7/10 : ℝ)^4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hsmall α hα) 4
    have hphase := arcIntegrand_abs_le primes a (fun x => powerAverage b L x ^ 6) z α
    simp only [norm_pow] at hphase
    have hpow := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖powerAverage b L α‖)
    unfold powerMoment primeDensity
    have hm := mul_le_mul_of_nonneg_left hpow (sq_nonneg ‖primeSum primes a α‖)
    unfold primeDensity at hphase
    nlinarith [neg_abs_le (arcIntegrand primes a (fun x => powerAverage b L x ^ 6) z α)]

def InDirectionalDomain (w : ℂ) : Prop :=
  ‖w‖ ≤ 774/1000 ∧
    ∀ j ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ),
      w.re * Real.cos (j * Real.pi / 8) + w.im * Real.sin (j * Real.pi / 8) ≤
          regionProjectionThreshold j ∧
      w.re * Real.cos (j * Real.pi / 8) - w.im * Real.sin (j * Real.pi / 8) ≤
          regionProjectionThreshold j

theorem directional_polynomial_bound {w : ℂ} (h : InDirectionalDomain w) :
    ‖w^3 * (w^2 - (7/25 : ℂ))‖ < 165/1000 := by
  have hr : w.re ^ 2 + w.im ^ 2 ≤ (774 / 1000 : ℝ) ^ 2 := by
    simpa [Complex.sq_norm w, Complex.normSq_apply, pow_two] using
      pow_le_pow_left₀ (norm_nonneg w) h.1 2
  have hb := region_polynomial_sq_bound hr h.2
  have hc : ((7/25 : ℝ) : ℂ) = (7/25 : ℂ) := by norm_num
  have hs : ‖w^3 * (w^2 - (7/25 : ℂ))‖^2 < (165/1000 : ℝ)^2 := by
    rw [← hc, signed_polynomial_sq, Complex.sq_norm w, Complex.normSq_apply]
    simpa [pow_two] using hb
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hs

/-- The signed comparison with the polynomial bound supplied by the
verified directional domain. -/
theorem seven_of_arc_bounds {z : GaussianInt} {b L : ℕ}
    (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (hp : ∀ p ∈ primes, Prime p) (ha : ∀ p ∈ primes, 0 ≤ a p)
    (bounds : ArcBounds torusHaar
      (arcIntegrand primes a
        (fun x => powerAverage b L x ^ 7 - (7/25 : ℂ) * powerAverage b L x ^ 5) z)
      (powerMoment primes a b L) (814/1000) (4746/1000) (1/10000))
    (hsmall : ∀ α ∈ bounds.majorᶜ \ bounds.exceptional, InDirectionalDomain (powerAverage b L α)) :
    RepresentsExactly z 7 := by
  apply representsExactly_of_fourierCount_pos hp (a := a) (b := b) (L := L)
  have hP := ((continuous_powerAverage b L).pow 7).sub
    (((continuous_powerAverage b L).pow 5).const_mul (7/25 : ℂ))
  have h := arc_lower bounds (arcIntegrand_integrable _ _ hP z)
    (powerMoment_integrable _ _ b L) (fun _ => by unfold powerMoment primeDensity; positivity)
    (show 0 ≤ (165/1000 : ℝ) by positivity) (fun α hα => ?_)
  · have hpos := (mul_pos (by norm_num) bounds.scale_pos).trans_le h
    have hc : ((7 / 25 : ℝ) : ℂ) = (7/25 : ℂ) := by norm_num
    rw [← hc, ← signedCount_eq_integral] at hpos
    linarith [fourierCount_nonneg ha b L z 5]
  · have hc : ((7/25 : ℝ) : ℂ) = (7/25 : ℂ) := by norm_num
    have hdom := signed_polynomial_domination (c := (7/25 : ℝ))
      (show ‖powerAverage b L α ^ 3 * (powerAverage b L α ^ 2 - ((7/25 : ℝ) : ℂ))‖
          ≤ 165/1000 by simpa [hc] using (directional_polynomial_bound (hsmall α hα)).le)
    rw [hc] at hdom
    have hphase := arcIntegrand_abs_le primes a
      (fun x => powerAverage b L x ^ 7 - (7/25 : ℂ) * powerAverage b L x ^ 5) z α
    have hm := hphase.trans (mul_le_mul_of_nonneg_left hdom (sq_nonneg ‖primeSum primes a α‖))
    unfold primeDensity at hm
    unfold powerMoment primeDensity
    nlinarith [neg_abs_le (arcIntegrand primes a
      (fun x => powerAverage b L x ^ 7 - (7/25 : ℂ) * powerAverage b L x ^ 5) z α)]

end
end GaussianLinnik
