import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Major/minor coupling and coefficient budgets

The prime-sum, sieve, and numerical enclosure estimates are inputs. This file proves
the integral coupling, the bookkeeping of the two distinct major-arc subtractions,
and the resulting threshold and coefficient inequalities.
-/

open MeasureTheory
open scoped BigOperators

namespace Linnik

noncomputable section

/-- The normalized measure `|T|² dα / (2E₂)` with Haar base measure. -/
def normalizedPrimeMeasure {α : Type*} [MeasurableSpace α]
    (haar : Measure α) (T : α → ℂ) (E₂ : ℝ) : Measure α :=
  haar.withDensity (fun x => ENNReal.ofReal (‖T x‖ ^ 2 / (2 * E₂)))

/-- The eighteenth moment of `z` for the normalized prime measure. -/
def normalizedM9 {α : Type*} [MeasurableSpace α]
    (haar : Measure α) (T z : α → ℂ) (E₂ : ℝ) : ℝ :=
  ∫ x, ‖z x‖ ^ 18 ∂normalizedPrimeMeasure haar T E₂

/-- The real part of the normalized Fourier coefficient on `arcs`. For
the full-circle coefficient the phase is `e(-Nα)` and the coefficient is real. -/
def normalizedCoefficientOn {α : Type*} [MeasurableSpace α]
    (haar : Measure α) (T P phase : α → ℂ) (E₂ : ℝ) (arcs : Set α) : ℝ :=
  (∫ x in arcs, T x ^ 2 * P x * phase x / ((2 * E₂ : ℝ) : ℂ) ∂haar).re

/-- The same normalized measure controls the absolute coefficient with
`T²` and the moment with `|T|²`. The Fourier phase has modulus one. -/
theorem normalizedCoefficientOn_abs_le {α : Type*} [MeasurableSpace α]
    (haar : Measure α) (T P phase : α → ℂ) {E₂ : ℝ} {arcs : Set α}
    (hE₂ : 0 < E₂) (hT : Measurable T) (harcs : MeasurableSet arcs)
    (hphase : ∀ x, ‖phase x‖ = 1) :
    |normalizedCoefficientOn haar T P phase E₂ arcs| ≤
      ∫ x in arcs, ‖P x‖ ∂normalizedPrimeMeasure haar T E₂ := by
  have hdenom : (0 : ℝ) < 2 * E₂ := by positivity
  have hdensity : Measurable (fun x => ENNReal.ofReal (‖T x‖ ^ 2 / (2 * E₂))) :=
    ((hT.norm.pow_const (2 : ℕ)).div_const _).ennreal_ofReal
  unfold normalizedCoefficientOn normalizedPrimeMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdensity
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ harcs]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hdenom.le)]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE₂,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hphase, mul_one, smul_eq_mul]
  rw [div_mul_eq_mul_div]

def minorCost (h pairUpper majorLower exceptional : ℝ) : ℝ :=
  h * (pairUpper - majorLower) + exceptional

section Integrals

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {major : Set α} {f quadratic : α → ℝ} {h pairUpper majorLower exceptional : ℝ}

/-- The minor-arc coupling used in (22), (25), and (36). Only the **minor**
quadratic mass is charged at rate `h`. -/
theorem minor_integral_le (hmajor : MeasurableSet major)
    (hf : IntegrableOn f majorᶜ ν) (hquadratic : Integrable quadratic ν) (hh : 0 ≤ h)
    (hpair : (∫ x, quadratic x ∂ν) ≤ pairUpper)
    (hlower : majorLower ≤ ∫ x in major, quadratic x ∂ν)
    (hexceptional : (∫ x in majorᶜ, max (f x - h * quadratic x) 0 ∂ν) ≤ exceptional) :
    (∫ x in majorᶜ, f x ∂ν) ≤ minorCost h pairUpper majorLower exceptional := by
  have hscaled : IntegrableOn (fun x => h * quadratic x) majorᶜ ν :=
    hquadratic.restrict.const_mul h
  have hpositive : IntegrableOn (fun x => max (f x - h * quadratic x) 0) majorᶜ ν :=
    (hf.sub hscaled).pos_part
  have hmass : (∫ x in majorᶜ, quadratic x ∂ν) ≤ pairUpper - majorLower := by
    have hsplit := integral_add_compl hmajor hquadratic
    linarith
  calc
    (∫ x in majorᶜ, f x ∂ν) ≤
        ∫ x in majorᶜ, h * quadratic x + max (f x - h * quadratic x) 0 ∂ν := by
      apply integral_mono hf (hscaled.add hpositive)
      intro x
      change f x ≤ h * quadratic x + max (f x - h * quadratic x) 0
      have := le_max_left (f x - h * quadratic x) 0
      linarith
    _ = h * (∫ x in majorᶜ, quadratic x ∂ν) +
        (∫ x in majorᶜ, max (f x - h * quadratic x) 0 ∂ν) := by
      rw [integral_add hscaled hpositive, integral_const_mul]
    _ ≤ minorCost h pairUpper majorLower exceptional :=
      add_le_add (mul_le_mul_of_nonneg_left hmass hh) hexceptional

/-- Equation (22) for the normalized eighteenth moment. -/
theorem normalizedM9_major_minor (haar : Measure α) (T z : α → ℂ) (E₂ : ℝ)
    (hmajor : MeasurableSet major) (hh : 0 ≤ h) {majorUpper : ℝ}
    (hf : Integrable (fun x => ‖z x‖ ^ 18) (normalizedPrimeMeasure haar T E₂))
    (hquadratic : Integrable (fun x => ‖z x‖ ^ 2) (normalizedPrimeMeasure haar T E₂))
    (hupper : (∫ x in major, ‖z x‖ ^ 18 ∂normalizedPrimeMeasure haar T E₂) ≤ majorUpper)
    (hpair : (∫ x, ‖z x‖ ^ 2 ∂normalizedPrimeMeasure haar T E₂) ≤ pairUpper)
    (hlower : majorLower ≤ ∫ x in major, ‖z x‖ ^ 2 ∂normalizedPrimeMeasure haar T E₂)
    (hexceptional : (∫ x in majorᶜ, max (‖z x‖ ^ 18 - h * ‖z x‖ ^ 2) 0
      ∂normalizedPrimeMeasure haar T E₂) ≤ exceptional) :
    normalizedM9 haar T z E₂ ≤ majorUpper + minorCost h pairUpper majorLower exceptional := by
  unfold normalizedM9
  rw [← integral_add_compl hmajor hf]
  exact add_le_add hupper (minor_integral_le hmajor hf.integrableOn hquadratic
    hh hpair hlower hexceptional)

/-- The absolute minor-arc coefficient bound used for both choices of
polynomial. For twelve powers, the exceptional term can include dyadic mass. -/
theorem normalizedCoefficient_minor_le
    (haar : Measure α) (T P phase : α → ℂ) {E₂ : ℝ}
    (hE₂ : 0 < E₂) (hT : Measurable T) (hphase : ∀ x, ‖phase x‖ = 1)
    (hmajor : MeasurableSet major) (hh : 0 ≤ h)
    (hf : IntegrableOn (fun x => ‖P x‖) majorᶜ (normalizedPrimeMeasure haar T E₂))
    (hquadratic : Integrable quadratic (normalizedPrimeMeasure haar T E₂))
    (hpair : (∫ x, quadratic x ∂normalizedPrimeMeasure haar T E₂) ≤ pairUpper)
    (hlower : majorLower ≤ ∫ x in major, quadratic x ∂normalizedPrimeMeasure haar T E₂)
    (hexceptional : (∫ x in majorᶜ, max (‖P x‖ - h * quadratic x) 0
      ∂normalizedPrimeMeasure haar T E₂) ≤ exceptional) :
    |normalizedCoefficientOn haar T P phase E₂ majorᶜ| ≤
      minorCost h pairUpper majorLower exceptional :=
  (normalizedCoefficientOn_abs_le haar T P phase hE₂ hT hmajor.compl hphase).trans
    (minor_integral_le hmajor hf hquadratic hh hpair hlower hexceptional)

/-- Splitting the positive-part integral off the extra dyadic neighborhoods in
(36). The bound `f ≤ 1` charges the full mass of the removed neighborhoods. -/
theorem positive_part_le_off_exception
    {minor extra : Set α} (hextra : MeasurableSet extra) (hh : 0 ≤ h)
    (hf : ∀ x ∈ minor, f x ≤ 1) (hq : ∀ x ∈ minor, 0 ≤ quadratic x)
    (hint : IntegrableOn (fun x => max (f x - h * quadratic x) 0) minor ν)
    (hmass : ν (minor ∩ extra) < ⊤) :
    (∫ x in minor, max (f x - h * quadratic x) 0 ∂ν) ≤
      (∫ x in minor \ extra, max (f x - h * quadratic x) 0 ∂ν) +
        ν.real (minor ∩ extra) := by
  have hbound : ‖∫ x in minor ∩ extra, max (f x - h * quadratic x) 0 ∂ν‖ ≤
      (1 : ℝ) * ν.real (minor ∩ extra) := by
    apply norm_setIntegral_le_of_norm_le_const hmass
    intro x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (mul_nonneg hh (hq x hx.1))).trans (hf x hx.1)) zero_le_one
  rw [← integral_inter_add_sdiff hextra hint]
  have hle := (le_abs_self (∫ x in minor ∩ extra, max (f x - h * quadratic x) 0 ∂ν)).trans
    (by simpa only [Real.norm_eq_abs, one_mul] using hbound)
  linarith

end Integrals

/-- The signed Ramanujan truncation in equation (18): the absolute tail is
charged before subtracting the selected quadratic contribution. -/
theorem major_quadratic_upper {actual diagonal truncated full tail mean : ℝ}
    (hexpand : actual = diagonal + truncated) (hfull : full ≤ mean)
    (htrunc : |truncated - full| ≤ tail) :
    actual ≤ diagonal + mean + tail := by
  have htail := (abs_le.mp htrunc).2
  linarith

/-- The major-arc quadratic lower bound in (20), or its analogue for the
twelve-power construction: first remove the Fourier tail, then replace the density. -/
theorem major_quadratic_lower {selected full truncated actual tail replacement : ℝ}
    (hselected : selected ≤ full) (htrunc : full - truncated ≤ tail)
    (hreplace : truncated - actual ≤ replacement) :
    selected - tail - replacement ≤ actual := by
  linarith

/-- The shared off-principal major cost in (21) and (35). On the unselected
moduli the high integrand is charged at the full quadratic mass. -/
theorem off_principal_major_upper
    {selectedHigh unselectedHigh unselectedQuadratic fullQuadratic selectedQuadratic
      selectedUpper fullUpper selectedLower replacement actual : ℝ}
    (hpartition : fullQuadratic = selectedQuadratic + unselectedQuadratic)
    (hdomination : unselectedHigh ≤ unselectedQuadratic)
    (hselected : selectedHigh ≤ selectedUpper) (hfull : fullQuadratic ≤ fullUpper)
    (hlower : selectedLower ≤ selectedQuadratic)
    (hreplace : actual ≤ selectedHigh + unselectedHigh + replacement) :
    actual ≤ selectedUpper + (fullUpper - selectedLower) + replacement := by
  linarith

/-- The budget in the conclusion of the eighteenth-moment proof. -/
def momentBudget18 (majorUpper minorUpper epsilonUpper : ℝ) : ℝ :=
  majorUpper - 1 + minorUpper + 4 * epsilonUpper

/-- The reflection threshold, with explicit margin `1 - budget`. This is the
algebraic comparison in §5; application of the reflection lemma is separate. -/
theorem m9_reflection_threshold {m9 ε budget : ℝ} (hm9 : m9 ≤ 1 + budget - 4 * ε) :
    m9 ≤ 2 * (1 - ε) ^ 2 - (1 - budget) := by
  nlinarith [sq_nonneg ε]

theorem m9_from_correction_budget {m9 ε εUpper majorUpper minorUpper budget : ℝ}
    (hm9 : m9 ≤ majorUpper + minorUpper) (hε : ε ≤ εUpper)
    (hbudget : momentBudget18 majorUpper minorUpper εUpper ≤ budget) :
    m9 ≤ 2 * (1 - ε) ^ 2 - (1 - budget) := by
  apply m9_reflection_threshold
  unfold momentBudget18 at hbudget
  linarith

theorem m9_published_margin {m9 ε budget : ℝ}
    (hm9 : m9 ≤ 1 + budget - 4 * ε) (hbudget : budget ≤ 0.912918 ∨ budget ≤ 0.491251) :
    m9 ≤ 2 * (1 - ε) ^ 2 - 0.087082 := by
  have h := m9_reflection_threshold hm9
  rcases hbudget with hbudget | hbudget <;> linarith

/-- The direct coefficient budget (25), with `majorOff` equal to `U₁₇ - 1`. -/
def directBudget17 (majorOff eta truncation minorUpper : ℝ) : ℝ :=
  majorOff + eta + truncation + minorUpper

theorem direct17_gap {coefficient principal majorRest minor majorOff eta truncation minorUpper : ℝ}
    (hsplit : coefficient = principal + majorRest + minor)
    (hprincipal : 1 - eta - truncation ≤ principal)
    (hmajor : |majorRest| ≤ majorOff) (hminor : |minor| ≤ minorUpper) :
    1 - directBudget17 majorOff eta truncation minorUpper ≤ coefficient := by
  have hmajorLower := (abs_le.mp hmajor).1
  have hminorLower := (abs_le.mp hminor).1
  unfold directBudget17
  linarith

theorem direct17_positive {coefficient budget : ℝ}
    (hcoefficient : 1 - budget ≤ coefficient) (hbudget : budget < 1) :
    0 < coefficient := by
  linarith

/-- The absolute coefficient budget (27) for the terms whose shift is too
small to split into twelve powers. `b k` counts the eligible ordered tuples. -/
def small12Budget (d : ℕ) (ell J : ℝ) (b : ℕ → ℕ) : ℝ :=
  (4 / 3) * ell ^ 2 * (5 / 4) ^ d *
    ∑ k ∈ Finset.Ico (12 - d) 12,
      (d.choose (12 - k) : ℝ) * (1 / 5) ^ (12 - k) * (b k : ℝ) / J ^ k

/-- The alternating signs of the binomial coefficients cause no difficulty:
after vanishing of the degree-twelve contribution and the splittable shifts,
bound the absolute value of each remaining term. The normalized mass bound
per degree is obtained by counting prime pairs and small tuples in (27). -/
theorem signed_small12_le (d : ℕ) (ell J : ℝ) (b : ℕ → ℕ) (mass : ℕ → ℝ)
    (hmass : ∀ k ∈ Finset.Ico (12 - d) 12,
      0 ≤ mass k ∧ mass k ≤ (4 / 3) * ell ^ 2 * (b k : ℝ) / J ^ k) :
    |(5 / 4 : ℝ) ^ d * ∑ k ∈ Finset.Ico (12 - d) 12,
      ((d.choose (12 - k) : ℝ) * (-1 / 5 : ℝ) ^ (12 - k) * mass k)| ≤
      small12Budget d ell J b := by
  let s := Finset.Ico (12 - d) 12
  let term := fun k : ℕ => (d.choose (12 - k) : ℝ) * (-1 / 5 : ℝ) ^ (12 - k) * mass k
  let cap := fun k : ℕ => (d.choose (12 - k) : ℝ) * (1 / 5 : ℝ) ^ (12 - k) *
    (b k : ℝ) / J ^ k
  have hterm : ∀ k ∈ s, |term k| ≤ (4 / 3 * ell ^ 2) * cap k := by
    intro k hk
    rcases hmass k hk with ⟨hnonneg, hupper⟩
    dsimp [term, cap]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hnonneg, abs_of_nonneg (Nat.cast_nonneg _),
      show |(-1 / 5 : ℝ)| = 1 / 5 by norm_num]
    calc
      _ ≤ ((d.choose (12 - k) : ℝ) * (1 / 5 : ℝ) ^ (12 - k)) *
          ((4 / 3) * ell ^ 2 * (b k : ℝ) / J ^ k) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by ring
  have hsum : |∑ k ∈ s, term k| ≤ (4 / 3 * ell ^ 2) * ∑ k ∈ s, cap k := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  change |(5 / 4 : ℝ) ^ d * ∑ k ∈ s, term k| ≤
    (4 / 3) * ell ^ 2 * (5 / 4) ^ d * ∑ k ∈ s, cap k
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (5 / 4 : ℝ) ^ d)).trans_eq (by ring)

/-- Derive the per-degree mass bound from nonnegative weights on the small
tuples. The upper bound per tuple in the application is the ordered prime-pair
count times the maximal weight, divided by `2E₂ J^k`. -/
theorem small12_mass_le {ι : Type*} (tuples : Finset ι) (weight : ι → ℝ) {ell J : ℝ}
    (k : ℕ) (hweight : ∀ i ∈ tuples, 0 ≤ weight i ∧
      weight i ≤ (4 / 3) * ell ^ 2 / J ^ k) :
    0 ≤ (∑ i ∈ tuples, weight i) ∧
      (∑ i ∈ tuples, weight i) ≤ (4 / 3) * ell ^ 2 * (tuples.card : ℝ) / J ^ k := by
  refine ⟨Finset.sum_nonneg (fun i hi => (hweight i hi).1), ?_⟩
  calc
    _ ≤ ∑ _ ∈ tuples, (4 / 3) * ell ^ 2 / J ^ k :=
      Finset.sum_le_sum (fun i hi => (hweight i hi).2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The twelve-power budget (38), including the unsplittable signed terms. -/
def directBudget12 (majorOff taylorLoss truncation small minorUpper dyadic : ℝ) : ℝ :=
  majorOff + taylorLoss + truncation + small + minorUpper + dyadic

theorem direct12_gap
    {coefficient principal majorRest minor majorOff taylorLoss truncation small minorUpper dyadic : ℝ}
    (hsplit : coefficient = principal + majorRest + minor)
    (hprincipal : 1 - taylorLoss - truncation ≤ principal)
    (hmajor : |majorRest| ≤ majorOff) (hminor : |minor| ≤ minorUpper + dyadic) :
    1 - directBudget12 majorOff taylorLoss truncation small minorUpper dyadic ≤
      coefficient - small := by
  have hmajorLower := (abs_le.mp hmajor).1
  have hminorLower := (abs_le.mp hminor).1
  unfold directBudget12
  linarith

/-- Exceeding the absolute no-representation bound contradicts absence of a
representation, even though the polynomial has signed coefficients. -/
theorem direct12_representation {Rep : Prop} {coefficient small budget : ℝ}
    (hgap : 1 - budget ≤ coefficient - small) (hbudget : budget < 1)
    (hsmall : ¬ Rep → |coefficient| ≤ small) : Rep := by
  by_contra hnone
  have hupper := (abs_le.mp (hsmall hnone)).2
  linarith

/-- Combine the signed Fourier expansion under nonrepresentation with the
strict positive gap. Only the small-shift expansion and per-degree mass
estimates are required as arithmetic inputs. -/
theorem direct12_representation_of_signed_mass
    {Rep : Prop} {coefficient budget : ℝ} (d : ℕ) (ell J : ℝ)
    (b : ℕ → ℕ) (mass : ℕ → ℝ)
    (hgap : 1 - budget ≤ coefficient - small12Budget d ell J b) (hbudget : budget < 1)
    (hexpand : ¬ Rep → coefficient = (5 / 4 : ℝ) ^ d *
      ∑ k ∈ Finset.Ico (12 - d) 12,
        ((d.choose (12 - k) : ℝ) * (-1 / 5 : ℝ) ^ (12 - k) * mass k))
    (hmass : ∀ k ∈ Finset.Ico (12 - d) 12,
      0 ≤ mass k ∧ mass k ≤ (4 / 3) * ell ^ 2 * (b k : ℝ) / J ^ k) :
    Rep := by
  apply direct12_representation hgap hbudget
  intro hnone
  rw [hexpand hnone]
  exact signed_small12_le d ell J b mass hmass

end

end Linnik
