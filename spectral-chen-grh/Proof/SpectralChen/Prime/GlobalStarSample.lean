import SpectralChen.Prime.GlobalStarBudget

/-! The actual observation on the positive and marked rows. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset
open scoped Classical

def rough (z : ℝ) (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, z < (p : ℝ)

def starred (N : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ range N, if q ∣ N-n ∧ rough z (N-n)
    then starWeight N (starPrimes N z q) n else 0

end SpectralChen.Intervals.Rows.Quadratic
