import SpectralChen.MellinBridge
import SpectralChen.EndpointCertified
import SpectralChen.SamplingTheorem
import SpectralChen.BoxVerified

/-!
# Chen's theorem on the reflected integer graph

The progression estimates combine the prime-box theorem and the limit of
the ordered prime sampler. All Mellin residues and all numerical bounds are
evaluated at the same four profiles.
-/

noncomputable section
namespace SpectralChen

theorem progressions : Matrix.ProgressionEstimates :=
  Sampling.layers.progressions Boxes.uniform_verified

theorem compact_moments : CompactMoments shapeSections Shape.K :=
  Matrix.compact Mellin.kernelEstimates progressions

theorem matrix_limits : FourLimits singularSeries reflectedWaves rowIntegral columnIntegral :=
  transfer compact_moments

/-- The central representations are counted in addition to the entire complement. -/
theorem quantitative :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N :=
  quantitative_of_compact compact_moments Endpoint.row_bound.le Endpoint.column_bound.le

theorem positive_count :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < R₁ N + R₂ N := by
  obtain ⟨N₀,h⟩ := quantitative
  refine ⟨N₀,fun N hn he => ?_⟩
  have hs := singularSeries_pos N
  have hp : (0:ℝ) < (R₁ N:ℝ) + R₂ N := lt_of_le_of_lt (by positivity) (h N hn he)
  exact_mod_cast hp

theorem ordinary : EventuallyChen :=
  Endpoint.ordinary compact_moments

/-- Repeated prime factors are included in the product alternative. -/
theorem ordinary_explicit :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q*r) := by
  obtain ⟨N₀,h⟩ := ordinary
  exact ⟨N₀,fun N hN he => represents_iff.mp (h N hN he)⟩

end SpectralChen
