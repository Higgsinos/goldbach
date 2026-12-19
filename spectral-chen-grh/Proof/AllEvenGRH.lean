import Chen.Count.OmegaCount
import Chen.Intervals.S02.S02
import Chen.Intervals.S03.S03
import Chen.Intervals.S45.S45

/-!
# Chen representations from character and Mellin spectra

The zero hypothesis is an argument of each theorem. The proof uses
the quadratic prime transform, the two character projections of the
ordered three-prime sample, and signed comparison on divisibility rows.
`Fourier.Rectangle.centered_bound` is the fixed-modulus estimate.
`Cell.T8_T9` integrates it on the critical line.

`quantitative_all` counts each first prime once and retains products
of two distinct primes. `chen_grh` restores the prime squares by an
exact identity. `chen_statement` exposes the quantifiers on the zeros
and on the representation. The lower endpoint is checked in Lean.
-/
namespace SignedReflection
open Packets.Quantitative Targets Real

/-- The same uniform lower bound holds with distinct factors in the
semiprime alternative. -/
theorem quantitative_all (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 21 with h|h
  · exact below21 G N hn he h
  rcases lt_or_ge (log N) 42.28 with h'|h'
  · exact Reciprocal.Micro.s03 G N hn he h h'
  exact Reciprocal.Tiny.above42_28 G N hn he h'

/-- The ordinary Chen count, with the two prime factors counted with
multiplicity. There is no restriction on the size of the first prime. -/
theorem chen_grh (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) < ((Rj N 1 + Rj N 2 : ℕ) : ℝ) := by
  rw [counts_exact]
  exact (quantitative_all G N hn he).trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem count_positive (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    0 < Rj N 1 + Rj N 2 := by
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) (chen_grh G N hn he))

theorem all_even_grh (G : GRH) : allEven := by
  intro N hn he
  have h4 : 4 ≤ N := by obtain ⟨k,hk⟩ := he; omega
  exact solution_of_count (by positivity) (quantitative_all G N h4 he)

/-- The zero condition and the representation are given explicitly,
without any table, interval, density or finite-verification hypotheses. -/
theorem chen_statement
    (hz : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2)
    (hL : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
    (N : ℕ) (hn : 2 < N) (he : Even N) :
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p+q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p+q*r) :=
  all_even_grh ⟨hz,hL⟩ N hn he

#print axioms quantitative_all
#print axioms chen_grh
#print axioms count_positive
#print axioms all_even_grh
#print axioms chen_statement
#check chen_statement
end SignedReflection
