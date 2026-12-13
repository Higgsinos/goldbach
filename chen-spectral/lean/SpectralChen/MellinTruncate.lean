import SpectralChen.MellinPole
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-! # Explicit approximation of zeta in its half-plane of absolute convergence -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Filter Set
open scoped Topology

def dirSum (s : ℂ) (m : ℕ) := ∑ n ∈ Finset.range m, (n:ℂ)^(-s)

lemma dir_limit {s : ℂ} (hs : 1 < s.re) : Tendsto (dirSum s) atTop (𝓝 (riemannZeta s)) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  unfold dirSum
  simpa only [Complex.cpow_neg,one_div] using
    (Complex.summable_one_div_nat_cpow.mpr hs).hasSum.tendsto_sum_nat

variable {s : ℂ} {x y : ℝ}

lemma point_variation (hs : 1 < s.re) (hx : 1 ≤ x) (hy : x ≤ y) :
    ‖(y:ℂ)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖ / x^2 * (y-x) := by
  have hd (u : ℝ) (hu : u ∈ Icc x y) :=
    hasDerivAt_ofReal_cpow_const (show u ≠ 0 by linarith [hu.1])
      (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u:ℂ)^(-s)) (f' := fun u => -s*(u:ℂ)^(-s-1))
    (fun u hu => (hd u hu).hasDerivWithinAt) _ y ⟨hy,le_rfl⟩
  intro u hu
  have hu' := hx.trans hu.1
  have hp : 0 < u := by linarith
  rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.sub_re,
    Complex.neg_re,Complex.one_re,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ u^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hu' (by linarith)
    _ = (u^2)⁻¹ := by rw [Real.rpow_neg hp.le,Real.rpow_two]
    _ ≤ _ := by gcongr; exact hu.1

lemma one_step (hs : 1 < s.re) (hx : 1 ≤ x) :
    ‖(x:ℂ)^(-s) - ∫ y in x..x+1, (y:ℂ)^(-s)‖ ≤
      2*‖s‖*(1/x-1/(x+1)) := by
  have hi : IntervalIntegrable (fun y : ℝ => (y:ℂ)^(-s)) volume x (x+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact fun y hy => (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (by linarith [hy.1] : y ≠ 0))).continuousWithinAt
  have h : ‖∫ y in x..x+1, ((x:ℂ)^(-s)-(y:ℂ)^(-s))‖ ≤ ‖s‖/x^2*|x+1-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    rw [norm_sub_rev]
    exact (point_variation hs hx hy.1.le).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [hy.2]))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul,abs_one,mul_one] at h
  apply h.trans
  have hp : 0 < x := by linarith
  field_simp
  nlinarith [norm_nonneg s]

set_option maxHeartbeats 600000 in
theorem truncation (hs : 1 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖riemannZeta s - dirSum s m - (∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s))‖ ≤ 2*‖s‖/m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi := integrableOn_Ioi_cpow_of_lt (a := -s) (by simpa using hs) (c := m) (by linarith)
  have ht := intervalIntegral_tendsto_integral_Ioi (m:ℝ) hi
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply le_of_tendsto ((((dir_limit hs).sub_const (dirSum s m)).sub ht).norm)
  filter_upwards [eventually_ge_atTop m] with n hn
  change ‖dirSum s n - dirSum s m - (∫ x in (m:ℝ)..n, (x:ℂ)^(-s))‖ ≤ _
  have haux : ‖dirSum s n - dirSum s m - (∫ x in (m:ℝ)..n, (x:ℂ)^(-s))‖ ≤
      2*‖s‖*(1/m-1/(n:ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
      have hn1 := hm'.trans hn'
      have hi' : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume m n :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
          (hi.mono_set Ioc_subset_Ioi_self)
      have hi'' : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume n (n+1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (hi.mono_set (fun _ hx => hn'.trans_lt hx.1))
      rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals hi' hi'',
        show dirSum s (n+1) = dirSum s n+(n:ℂ)^(-s) from Finset.sum_range_succ _ _,
        show ∀ a b c d e : ℂ, a+b-c-(d+e) = (a-c-d)+(b-e) by intros; ring]
      exact (norm_add_le _ _).trans ((add_le_add ih (one_step hs hn1)).trans
        (by apply le_of_eq; ring))
  exact haux.trans (by rw [div_eq_mul_one_div (2*‖s‖)]; gcongr; exact sub_le_self _ (by positivity))

end SpectralChen.Mellin
