import SpectralChen.SharpCount
import SpectralChen.AbsoluteGraph
import SpectralChen.TwoFactorCredit

/-!
# Two comparisons with the same normalization

The first comparison keeps the two certified prices fixed and changes
only the treatment of the mixed term. The second keeps the arithmetic
sample and the calibration fixed, and charges the two-factor layer.
-/

noncomputable section
namespace SpectralChen
open Filter

theorem sign_comparison :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      0.001627 < certifiedPrice N - Absolute.signed N ∧
      certifiedPrice N - Absolute.signed N ≤ (reflectedWaves N).net N (H N) ∧
      certifiedPrice N - Absolute.unsigned N < -0.000018 := by
  apply eventually_even_iff.mp
  filter_upwards [signed_price,Absolute.absolute_lower,
    price_limit.eventually (Iio_mem_nhds (by norm_num : (0.001627043:ℝ) < 0.001628))]
    with N hN hn hp
  change certifiedPrice N < 0.001628 at hp
  exact ⟨hN.1,hN.2,by linarith only [hp,hn]⟩

theorem joint_comparison :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      0.001627 < TwoFactor.admissible N ∧
      0.309 < TwoFactor.admissible N - TwoFactor.primeOnly N ∧
      TwoFactor.primeOnly N < -0.15 ∧
      certifiedPrice N - Absolute.unsigned N < -0.000018 := by
  apply eventually_even_iff.mp
  filter_upwards [eventually_even_iff.mpr sign_comparison,
    eventually_even_iff.mpr TwoFactor.comparison] with N hs ht
  exact ⟨hs.1.trans_le hs.2.1,ht.2.1,ht.2.2,hs.2.2⟩

end SpectralChen
