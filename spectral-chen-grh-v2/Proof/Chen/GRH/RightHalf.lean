import Chen.GRH.CriticalStrip
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import OnePlusTwoGRH.Release.IndependentAnalytic

/-!
# Passing from critical zeros to a full-modulus hypothesis

The Euler factors at primes omitted by induction do not vanish on the
open right half-plane. The line of absolute convergence is included
using Dirichlet nonvanishing on the boundary.
-/
noncomputable section
namespace SignedReflection.Targets

open Finset DirichletCharacter

theorem GRH.primitive (g : GRH) {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1/2 < s.re) (hs' : s.re < 1) :
    LFunction χ s ≠ 0 := by
  have h0 : 0 < s.re := by linarith
  by_cases h : χ = 1
  · have hf : f = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp h)
    subst f
    rw [LFunction_modOne_eq]
    exact fun he => hs.ne' (g.1 s h0 hs' he)
  · exact fun he => hs.ne' (g.2 f χ hχ h s h0 hs' he)

theorem omit_euler_factor {f p : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have ht : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  have h : ‖χ p * (p : ℂ)^(-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt ht
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

theorem GRH.complete (g : GRH) : OnePlusTwoGRH.Release.Independent.DirichletGRH := by
  intro f hf χ s hs he
  rcases le_or_gt 1 s.re with h | h
  · exact LFunction_ne_zero_of_one_le_re χ he h
  have hs1 : s ≠ 1 := fun e => by simp [e] at h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have eq := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs1)
  rw [changeLevel_primitiveCharacter] at eq
  rw [eq]
  exact mul_ne_zero (g.primitive _ χ.primitiveCharacter_isPrimitive hs h)
    (Finset.prod_ne_zero_iff.mpr fun p hp =>
      omit_euler_factor _ (Nat.prime_of_mem_primeFactors hp) (by linarith only [hs]))

#print axioms GRH.complete
end SignedReflection.Targets
