import Second.ComposeEarly
import Second.Early.MicroCertified
import Second.Early.ShortBesselBridge
import Second.Frames.MiddleLowCoverage
import Second.Frames.MiddleMidCoverage
import Second.Flow.HighFinal

/-! The second spectral construction covers the complete analytic half-line above fourteen, beginning at the endpoint of the verified finite binary certificate. -/
namespace Second
open Real SignedReflection SignedReflection.Targets

/-- The complete second Lean proof, with only the two critical-line
hypotheses. The finite interval below fourteen is checked by the
independent binary certificate in `Second.Combine`. -/
theorem all_even_positive (hRH : OnLine riemannZeta)
    (hDir : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        χ.IsPrimitive → χ ≠ 1 → OnLine (DirichletCharacter.LFunction χ))
    {N : ℕ} (hN : 4≤N) (he : Even N) : 0<Rj N 1+Rj N 2 := by
  let G : GRH := ⟨hRH,hDir⟩
  apply combine_ranges G _ _ hN he
  · intro n hn he hl hu
    exact short_spectral_of_prices G Early.checked03 (Early.late03_reflected_fee G)
      (Frames.forty_reflected_fee G) (by omega) he hl hu
  · intro n hn he hl hu
    have hn' : 0<n := by omega
    by_cases h106 : log n<106
    · exact Flow.Compact.compact_mid_positive_of_reflection G he hn' hl h106
        (Frames.mid_reflected_fee G hn' he)
    · exact Flow.Compact.compact_high_positive G he hn' (le_of_not_gt h106) hu

/-- The actual ordinary representation, with multiplicities of both
possible prime factors retained. -/
theorem all_even_represents (hRH : OnLine riemannZeta)
    (hDir : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        χ.IsPrimitive → χ ≠ 1 → OnLine (DirichletCharacter.LFunction χ))
    {N : ℕ} (hN : 4≤N) (he : Even N) : SpectralChen.Represents N :=
  Rows.count_positive_imp_represents (all_even_positive hRH hDir hN he)

end Second

