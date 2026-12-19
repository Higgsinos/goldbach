import SpectralChen.Transfer.GlobalResolventSquare

/-! A square already indexed by its prime incurs exactly one additional
half-mark. Keep the transition from half to full price at y. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic Real Finset
variable {N : ℕ} {z y u : ℝ}

theorem exact_debit (N : ℕ) (hz : z ≤ u) (hy : u ≤ y) :
    SpectralChen.Intervals.Rows.debit .first N z y =
    (∑ q ∈ band N z y, S .first N z q)/2 +
    (∑ q ∈ band N z u, S .first N z (q^2))/2 +
    (∑ q ∈ outer N u, S .first N z (q^2))/2 +
    (∑ q ∈ outer N y, S .first N z (q^2))/2 := by
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  have h₁ := split_outer N (hz.trans hy) (fun q => S .first N z (q^2))
  have h₂ := split_outer N hz (fun q => S .first N z (q^2))
  linarith only [h₁,h₂]

theorem half_debit (N : ℕ) (hz : z ≤ u) (hy : u ≤ y) :
    SpectralChen.Intervals.Rows.debit .first N z y ≤
    (∑ q ∈ band N z y, S .first N z q)/2 +
    (∑ q ∈ band N z u, S .first N z (q^2))/2 +
    ∑ q ∈ outer N u, S .first N z (q^2) := by
  rw [exact_debit N hz hy]
  have h₁ := split_outer N hy (fun q => S .first N z (q^2))
  have h₂ : 0 ≤ ∑ q ∈ band N u y, S .first N z (q^2) :=
    sum_nonneg fun _ _ => S_nonneg _ _ _
  linarith only [h₁,h₂]

#print axioms half_debit
end SpectralChen.Resolvent.Finite.Corrections
