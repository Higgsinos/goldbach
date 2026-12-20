import SpectralChen.Reflection.GlobalOrderedActual

/-!
# Integrating the nonprincipal spectrum

The same modulus is used for the short-prime projection at every
height. Only after this estimate is in place do we integrate against
the absolute value of the Mellin transform of the reflected weight.
-/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D : ℝ}

def energy (N : ℕ) (K : ℝ → ℝ) :=
  (1 / (2*π)) * ∫ τ, K τ ^ 2 * ‖c.transform N τ‖

theorem integrated (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    |c.L N (residue N d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * c.energy N K := by
  let F := residue N d - reference d
  have he : c.L N F = c.L N (residue N d) - c.L N (reference d) := by
    simp only [L,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.integrand N F τ =
      ((c.rectangle N τ).original N d - (c.rectangle N τ).main d) * c.transform N τ := by
    rw [sub_mul,← c.residue_eq,← c.reference_eq N d τ (c.long_unit hD hY hd)]
    simp only [integrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.integrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖c.transform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.L_mellin (c.convergence hn),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold energy
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
