import Chen.Count.Quantitative
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Spectral hypothesis

The zero ordinates on the critical line supply the real frequencies
in the explicit formula. Nonprimitive characters are treated by
induction from the conductor and by the Euler factors removed there.
-/
noncomputable section
namespace SignedReflection.Targets

/-- Only zeros in the open strip are included. -/
def OnLine (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1/2

def GRH : Prop :=
  OnLine riemannZeta ∧
    ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      χ.IsPrimitive → χ ≠ 1 → OnLine (DirichletCharacter.LFunction χ)

end SignedReflection.Targets
