import Second.AllEvenGRH
import Second.Layers

/-! Public statements in terms of Mathlib's L-functions and arithmetic
function Ω. Both statements use the identical two spectral hypotheses. -/

namespace Second
open Finset
open scoped ArithmeticFunction.Omega Classical

section
variable (hζ : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2)
variable (hχ : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
    χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
include hζ hχ

/-- A prime is counted once in its layer. Ω counts prime factors with
multiplicity, including a repeated factor in the second layer. -/
theorem all_even_omega (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    0 < ((range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ Ω (N-p) = 1).card +
        ((range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ Ω (N-p) = 2).card := by
  rw [← layer_eq_omega, ← layer_eq_omega]
  exact all_even_positive hζ hχ (N := N) hN he

/-- Every even natural number from four onwards is a sum of two primes
or a sum of a prime and a product of two primes. -/
theorem all_even_chen (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ N = p+q*r :=
  (joint_layers N).mp (all_even_positive hζ hχ (N := N) hN he)

end
#print axioms all_even_omega
#print axioms all_even_chen
end Second
