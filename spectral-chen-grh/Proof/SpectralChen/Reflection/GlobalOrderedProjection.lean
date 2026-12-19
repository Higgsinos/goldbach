import SpectralChen.Reflection.GlobalOrderedMellin

/-! Identification of the arithmetic integral with the existing signed
character rectangles. The short prime can be a nonunit. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed MeasureTheory
variable (c : Cell) {N : ℕ}

theorem P_factors (D : ℝ) : (P D).primeFactors = primes D :=
  Nat.primeFactors_prod fun _ h => (mem_filter.mp h).2.1

theorem P_sqfree (D : ℝ) : Squarefree (P D) := by
  have h := Nat.squarefree_prod_primeFactors (P D)
  rw [P_factors] at h
  exact h

theorem avoid_projection (N u : ℕ) (D : ℝ) :
    (avoid N D u:ℂ) = projection (P D) ∅ 0 N u := by
  simp [projection,avoid,P_factors,apply_ite Complex.ofReal]

theorem spectrum (N : ℕ) (D τ : ℝ) :
    c.integrand N (avoid N D) τ =
      projected (c.rectangle N τ) (P D) ∅ 0 N * c.transform N τ := by
  simp only [integrand,sample,sum_product,projected,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [multiplier,prod,wave,Complex.ofReal_mul,avoid_projection,mellin_mul]
  ring

theorem L_projected (h : c.Convergence N) (D : ℝ) :
    (c.L N (avoid N D):ℂ) =
      ((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • ∫ τ,
        (∑ d ∈ (P D).divisors, monomial ∅ 0 d * (c.rectangle N τ).original N d)
          * c.transform N τ) := by
  rw [c.L_mellin h]
  simp_rw [c.spectrum,expanded _ (P_sqfree D)]

end SpectralChen.Intervals.Rows.Ordered.Cell
