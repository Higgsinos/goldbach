import SpectralChen.Perturbation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The inward displacement of the endpoints

For the first estimate, `μ` is the measure on the layers from three onwards.
For the second estimate it is the measure on the layers from four onwards.
We state all the second moments and the unshifted bounds as hypotheses.
-/

noncomputable section
namespace SpectralChen.Wave
open MeasureTheory

section Displacement

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrating the quadratic comparison gives the required bound without
differentiating an infinite layer sum. Here `v'` denotes the shifted wave. -/
theorem shifted_charge {u v v' : X → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (hd : Integrable (fun x => (v' x - v x) ^ 2) μ)
    (hp : Integrable (fun x => charge limitRatio (u x) (v x)) μ)
    (hp' : Integrable (fun x => charge ratio (u x) (v' x)) μ)
    (hA : (∫ x, u x ^ 2 ∂μ) ≤ 1) (hB : (∫ x, v x ^ 2 ∂μ) ≤ 4)
    (hdiff : (∫ x, (v' x - v x) ^ 2 ∂μ) ≤ gap / a)
    (hcert : (∫ x, charge limitRatio (u x) (v x) ∂μ) ≤ 0.08449 + 0.04312) :
    (∫ x, charge ratio (u x) (v' x) ∂μ) < 0.12762 := by
  have h₁ := hu.const_mul (0.000000021 : ℝ)
  have h₂ := hv.const_mul (0.000000001 : ℝ)
  have h₃ := hd.const_mul (12500000 : ℝ)
  have h := integral_mono hp' (hp.add ((h₁.add h₂).add h₃))
    (fun x => charge_upper (u x) (v x) (v' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hp ((h₁.add h₂).add h₃), integral_add (h₁.add h₂) h₃,
    integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul] at h
  norm_num [gap, a] at hdiff
  linarith only [hA, hB, hdiff, hcert, h]

theorem shifted_square {z z' : X → ℝ}
    (hz : Integrable (fun x => z x ^ 2) μ) (hz' : Integrable (fun x => z' x ^ 2) μ)
    (hd : Integrable (fun x => (z' x - z x) ^ 2) μ)
    (hdiff : (∫ x, (z' x - z x) ^ 2 ∂μ) ≤ alpha ^ 2 * gap / c)
    (hcert : (∫ x, z x ^ 2 ∂μ) ≤ 0.06925284) :
    (∫ x, z' x ^ 2 ∂μ) < 0.06926 := by
  have h₁ := hz.const_mul (0.00000002 : ℝ)
  have h₂ := hd.const_mul (50000001 : ℝ)
  have h := integral_mono hz' (hz.add (h₁.add h₂)) (fun x => square_upper (z x) (z' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hz (h₁.add h₂), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul] at h
  norm_num [alpha, j, beta, gap, c] at hdiff
  linarith only [hdiff, hcert, h]

end Displacement

/-- Density with respect to the smaller factor coordinate, including
the reciprocal product of the two coordinates. -/
def secondDensity (x : ℝ) : ℝ := a * penalty ratio (x/a) / (x * (1-x))

lemma ab_le : a ≤ b := by norm_num [a, b, gap]

lemma secondDomain {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < x ∧ 0 < 1-x ∧ b ≤ 1-x := by
  have hx' := hx.2
  exact ⟨a_pos.trans_le hx.1, by linarith [b_le], by linarith [b_le]⟩

theorem secondDensity_eq {x : ℝ} (hx : x ∈ Set.Icc a b) :
    secondDensity x =
      charge ratio (A [x,1-x]) (B [x,1-x]) / (x * (1-x)) := by
  obtain ⟨h₁, h₂⟩ := two_factor_reading hx.1 hx.2 (secondDomain hx).2.2
  have h₃ : A [x,1-x] ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h₁
    exact a_pos.ne h₁
  have h₄ : B [x,1-x] / A [x,1-x] = x / a := by
    conv_rhs => rw [← h₂, ← h₁]
    field_simp
  unfold secondDensity charge
  rw [h₄, h₁, max_eq_left (div_nonneg (secondDomain hx).1.le a_pos.le)]

theorem secondDensity_lower {x : ℝ} (hx : x ∈ Set.Icc a b) :
    c / d₀ ≤ secondDensity x := by
  obtain ⟨hx₀, hx₁, _⟩ := secondDomain hx
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hp : x/a/ratio ≤ penalty ratio (x/a) :=
    (response_cost ratio_ge (div_nonneg hx₀.le a_pos.le)).1
  have he : c / d₀ = 1 / ratio := by simp [ratio]
  rw [secondDensity, he, le_div_iff₀ (mul_pos hx₀ hx₁)]
  calc
    _ ≤ 1 / ratio * x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg x]
    _ = a * (x/a/ratio) := by
      have ha := a_pos.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp a_pos.le

theorem secondDensity_continuous : ContinuousOn secondDensity (Set.Icc a b) := by
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hh : Continuous (fun x : ℝ => response ratio (x/a)) := by
    unfold response
    have hx : Continuous (fun x : ℝ => x/a) := continuous_id.div_const _
    exact (continuous_const.mul hx).div
      ((continuous_const.add ((continuous_const.mul hx).div_const _)).sqrt.add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs).ne')
  have hp : Continuous (fun x : ℝ => penalty ratio (x/a)) := by
    unfold penalty
    exact hh.add ((hh.pow 2).mul continuous_const)
  unfold secondDensity
  apply ContinuousOn.div (continuous_const.mul hp).continuousOn
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  intro x hx
  exact (mul_pos (secondDomain hx).1 (secondDomain hx).2.1).ne'

/-- Charging only this subinterval of the two-factor layer already
exhausts the entire available constant. -/
theorem second_integral_exceeds : c < ∫ x in a..b, secondDensity x := by
  have hint : IntervalIntegrable secondDensity volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc ab_le secondDensity_continuous
  have hm := intervalIntegral.integral_mono_on ab_le
    (intervalIntegrable_const (c := c/d₀)) hint (fun _ hx => secondDensity_lower hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
  exact second_layer_exceeds.trans_le hm

end SpectralChen.Wave
