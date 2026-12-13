import SpectralChen.IsometrySimplex
import SpectralChen.CubatureWeighted
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform simplex measure and its polynomial moments

This measure is the same nested Lebesgue integral as in the shape
symmetrization. All barycentric coordinates are retained, padded by zeros.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def pad : List ℝ → Stream
  | [] => 0
  | x::l => push (x,pad l)

theorem measurable_pad {α : Type} [MeasurableSpace α] {L : α → List ℝ}
    (hl : Coordinates L) : Measurable (fun x => pad (L x)) := by
  induction hl with
  | nil => exact measurable_const
  | cons hx _ ih => exact measurable_push.comp (hx.prodMk ih)

def flat : ℕ → ℝ → Measure Stream
  | 0, z => Measure.dirac (pad [z])
  | n+1, z => (seg z).bind (fun x => (flat n (z-x)).map fun r => push (x,r))

theorem flat_eq (n : ℕ) (z : ℝ) {f : Stream → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂flat n z) = simplex n z (fun l => f (pad l)) := by
  induction n generalizing z f with
  | zero => rw [flat, lintegral_dirac' _ hf, simplex]
  | succ n ih =>
    have hg (x : ℝ) : Measurable (fun r : Stream => push (x,r)) :=
      measurable_push.comp (measurable_const.prodMk measurable_id)
    have hk : Measurable (fun x => (flat n (z-x)).map fun r => push (x,r)) := by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      let g := s.indicator (1 : Stream → ℝ≥0∞)
      have hm : Measurable g := measurable_const.indicator hs
      have he (x : ℝ) : ((flat n (z-x)).map fun r => push (x,r)) s =
          simplex n (z-x) (fun l => g (pad (x::l))) := by
        rw [← lintegral_indicator_one hs, lintegral_map hm (hg x)]
        exact ih (z-x) (hm.comp (hg x))
      simp_rw [he]
      exact sections (H := fun l => g (pad l)) n z (fun {_} _ {_} hl => hm.comp (measurable_pad hl))
    rw [flat, Measure.lintegral_bind hk.aemeasurable hf.aemeasurable, simplex]
    apply lintegral_congr
    intro x
    rw [lintegral_map hf (hg x)]
    exact ih (z-x) (hf.comp (hg x))

theorem beta_nat (m n : ℕ) (z : ℝ) :
    (∫ x in (0:ℝ)..z, x^m * (z-x)^n) =
    z^(m+n+1) * (m.factorial * (n.factorial : ℝ)) / (m+n+1).factorial := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_left (f := fun x => x^n), sub_self, sub_zero,
      integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero, Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ m ih =>
    have hu (x : ℝ) : HasDerivAt (fun t => t^(m+1)) (((m:ℝ)+1)*x^m) x := by
      simpa using (hasDerivAt_pow (m+1) x)
    have hv (x : ℝ) : HasDerivAt (fun t => (z-t)^(n+1)) (-((n:ℝ)+1)*(z-x)^n) x := by
      rw [neg_mul]
      simpa using! (((hasDerivAt_id' x).const_sub z).pow (n+1))
    have hc := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := z) (u := fun t => t^(m+1)) (v := fun t => (z-t)^(n+1))
      (u' := fun x => ((m:ℝ)+1)*x^m) (v' := fun x => -((n:ℝ)+1)*(z-x)^n)
      (by fun_prop) (by fun_prop) (fun x _ => hu x) (fun x _ => hv x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    simp only [sub_self, zero_pow (by omega : n+1 ≠ 0), zero_pow (by omega : m+1 ≠ 0),
      mul_zero, zero_mul, sub_zero, zero_sub, mul_left_comm (_^(m+1)) (-((n:ℝ)+1)),
      mul_assoc ((m:ℝ)+1), intervalIntegral.integral_const_mul, ih] at hc
    rw [show m.succ+n+1 = m+(n+1)+1 by omega, Nat.factorial_succ m]
    push_cast
    have h₁ : 0 < (n:ℝ)+1 := by positivity
    have h₂ : 0 < ((m+(n+1)+1).factorial : ℝ) := by positivity
    rw [Nat.factorial_succ n] at hc
    push_cast at hc
    apply (mul_left_cancel₀ (neg_ne_zero.mpr h₁.ne'))
    rw [hc]
    ring

theorem flat_step (n : ℕ) (z : ℝ) {f : Stream → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂flat (n+1) z) = ∫⁻ x, ∫⁻ r, f (push (x,r)) ∂flat n (z-x) ∂seg z := by
  rw [flat_eq _ _ hf, simplex]
  apply lintegral_congr
  intro x
  exact (flat_eq n (z-x) (hf.comp
    (measurable_push.comp (measurable_const.prodMk measurable_id)))).symm

theorem integrated_power (m n : ℕ) {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (x^m) * ENNReal.ofReal ((z-x)^n * c) ∂seg z) =
    ENNReal.ofReal ((z^(m+n+1) * (m.factorial * (n.factorial : ℝ)) /
      (m+n+1).factorial) * c) := by
  have hi : Integrable (fun x : ℝ => x^m * (z-x)^n * c) (seg z) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[seg z] (fun x : ℝ => x^m * (z-x)^n * c) := by
    filter_upwards [ae_interior z] with x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) hc
  rw [← beta_nat m n z, intervalIntegral.integral_of_le hz.le,
    ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_interior z] with x hx
  rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]

end SpectralChen.Cubature
