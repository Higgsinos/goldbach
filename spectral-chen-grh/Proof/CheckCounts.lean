import AllEvenGRH
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Interval and multiplicity checks

`by_intervals` joins the eight compact ranges between the finite
certificate and the half-line. `chen_omega` checks the count against
Mathlib’s arithmetic function Ω. `if_no_binary` isolates the contribution
of two distinct prime factors when the binary count is zero.
-/
namespace SignedReflection
open SignedReflection.Packets.Quantitative SignedReflection.Targets
open scoped ArithmeticFunction.Omega
open Finset Real
open scoped Classical

/-- Check all eight adjacent range interfaces against the same
cardinality theorem, including the finite start and the unbounded tail. -/
theorem by_intervals (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N :=
  quantitative_of_intervals s02 Reciprocal.Micro.s03
    Reciprocal.Tiny.s04 Reciprocal.Tiny.s05
    Reciprocal.Lower.s06 Reciprocal.Lower.s07 Reciprocal.Lower.s08
    Reciprocal.S09.s09 G N hn he

/-- The multiplicity count uses the standard arithmetic function Ω.
In particular, a complementary prime square contributes once. -/
theorem chen_omega (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) <
      (((range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ Ω (N-p) = 1).card +
       ((range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ Ω (N-p) = 2).card : ℕ) :=
  chen_grh G N hn he

/-- The exact criterion works also for the small integers, independently
of GRH and of any cutoff. In the reverse implication no ordering or
squarefreeness is requested of the two given prime factors. -/
theorem omega_positive_iff (N : ℕ) : 0 < Rj N 1 + Rj N 2 ↔ solution N := by
  rw [counts_exact]
  unfold Rstar
  rw [←card_union_of_disjoint (square_separate N),card_pos]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    rcases mem_union.mp hp with h|h
    · obtain ⟨ht,hp,h⟩ := mem_filter.mp h
      have he := (Nat.add_sub_of_le (mem_range.mp ht).le).symm
      refine ⟨hp,?_⟩
      rcases h with hq | ⟨q,r,hq,hr,_,hf⟩
      · exact Or.inl ⟨N-p,hq,he⟩
      exact Or.inr ⟨q,r,hq,hr,he.trans (congrArg (p+·) hf)⟩
    obtain ⟨ht,hp,q,hq,hf⟩ := mem_filter.mp h
    refine ⟨hp,Or.inr ⟨q,q,hq,hq,?_⟩⟩
    rw [←sq,←hf,Nat.add_sub_of_le (mem_range.mp ht).le]
  · rintro ⟨p,hp,h⟩
    refine ⟨p,mem_union.mpr ?_⟩
    rcases h with ⟨q,hq,h⟩ | ⟨q,r,hq,hr,h⟩
    · have ht : p < N := by rw [h]; exact Nat.lt_add_of_pos_right hq.pos
      exact Or.inl (mem_filter.mpr ⟨mem_range.mpr ht,hp,Or.inl (by rwa [h,Nat.add_sub_cancel_left])⟩)
    have ht : p < N := by rw [h]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hq.pos hr.pos)
    have he : N-p = q*r := by rw [h,Nat.add_sub_cancel_left]
    rcases lt_trichotomy q r with hlt|heq|hgt
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr ht,hp,Or.inr ⟨q,r,hq,hr,hlt,he⟩⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr ht,hp,q,hq,by rw [he,heq,sq]⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_range.mpr ht,hp,
      Or.inr ⟨r,q,hr,hq,hgt,he.trans (Nat.mul_comm q r)⟩⟩)

/-- A binary failure forces the entire quantitative bound onto the
distinct-factor alternative. The factors are ordered to avoid duplication. -/
theorem if_no_binary (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N)
    (h : Rj N 1 = 0) :
    (N:ℝ)/(1000*(log N)^2) <
      (((range N).filter fun p => p.Prime ∧
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N = p+q*r).card : ℝ) := by
  apply (quantitative_all G N hn he).trans_le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hlt,hp,hm⟩ := mem_filter.mp hp
  rcases hm with hq|⟨q,r,hq,hr,hqr,hm⟩
  · have hempty : omegaLayer N 1 = ∅ := card_eq_zero.mp h
    have hw : p ∈ omegaLayer N 1 := mem_filter.mpr
      ⟨hlt,hp,hq.two_le,by rw [Nat.primeFactorsList_prime hq]; rfl⟩
    rw [hempty] at hw
    exact (notMem_empty _ hw).elim
  exact mem_filter.mpr ⟨hlt,hp,q,r,hq,hr,hqr,
    by rw [←hm,Nat.add_sub_of_le (mem_range.mp hlt).le]⟩

#print axioms by_intervals
#print axioms omega_positive_iff
#print axioms chen_omega
#print axioms if_no_binary
#check chen_omega
#check if_no_binary
end SignedReflection
