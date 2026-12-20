import Second.Flow.InfiniteAssembly
import Chen.Finite.BinaryQuant

/-! The independent finite binary certificate and the infinite spectral
range, with the remaining finite spectral ranges as inputs. -/
namespace Second

open Real SignedReflection SignedReflection.Targets

theorem binary_small_positive {N : ℕ} (hN : 4 ≤ N) (he : Even N) (h : log N < 14) :
    0 < Rj N 1+Rj N 2 := by
  have hsmall := SignedReflection.FiniteBits.single
    (SignedReflection.FiniteBits.below14 h) he hN
  rw [counts_exact]
  omega

theorem combine_ranges (G : GRH)
    (hShort : ∀ N : ℕ,4 ≤ N → Even N → 14 ≤ log N → log N < 56 → 0 < Rj N 1+Rj N 2)
    (hCompact : ∀ N : ℕ,4 ≤ N → Even N → 56 ≤ log N → log N < 4600 → 0 < Rj N 1+Rj N 2)
    {N : ℕ} (hN : 4 ≤ N) (he : Even N) :
    0 < Rj N 1+Rj N 2 := by
  by_cases h₀ : log N < 14
  · exact binary_small_positive hN he h₀
  by_cases h₁ : log N < 56
  · exact hShort N hN he (le_of_not_gt h₀) h₁
  by_cases h₂ : log N < 4600
  · exact hCompact N hN he (le_of_not_gt h₁) h₂
  exact Second.Flow.infinite_positive G he (by omega) (le_of_not_gt h₂)

theorem combine_representation (G : GRH)
    (hShort : ∀ N : ℕ,4 ≤ N → Even N → 14 ≤ log N → log N < 56 → 0 < Rj N 1+Rj N 2)
    (hCompact : ∀ N : ℕ,4 ≤ N → Even N → 56 ≤ log N → log N < 4600 → 0 < Rj N 1+Rj N 2)
    {N : ℕ} (hN : 4 ≤ N) (he : Even N) : SpectralChen.Represents N :=
  Second.Rows.count_positive_imp_represents (combine_ranges G hShort hCompact hN he)

end Second


