import SpectralChen.Box
import SpectralChen.SmallVerified

/-!
# Unconditional prime-box distribution
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Filter SpectralChen.Matrix
open scoped Topology

theorem uniform_verified : Uniform := boxes small_verified

theorem estimate_verified (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) :=
  uniform_verified.estimate f hδ hB hf hm

end SpectralChen.Boxes