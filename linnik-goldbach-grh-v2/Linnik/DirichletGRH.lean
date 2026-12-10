import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace Linnik

/-- The Dirichlet GRH predicate used in the reductions. The principal pole is excluded. -/
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

end Linnik
