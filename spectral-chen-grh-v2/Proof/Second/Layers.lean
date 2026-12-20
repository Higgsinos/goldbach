import Chen.Count.OmegaCount
import SpectralChen.Count.FactorCount
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Two exact counting identities, independent of the analytic hypotheses.
No ordering of the two factors is required. A square contributes a single
prime to the second layer. -/

namespace Second
open Finset SignedReflection
open scoped ArithmeticFunction.Omega Classical

theorem layer_eq_omega (N j : ℕ) :
    Rj N j = ((range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ Ω (N-p) = j).card := by
  rfl

theorem binary_layer (N : ℕ) :
    0 < Rj N 1 ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q := by
  rw [Rj, card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hlt,hprime,_,hlen⟩ := mem_filter.mp hp
    exact ⟨p,N-p,hprime,SpectralChen.prime_iff_length.mpr hlen,
      (Nat.add_sub_of_le (mem_range.mp hlt).le).symm⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by have := hq.pos; omega),hp,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨hq.two_le,SpectralChen.prime_iff_length.mp hq⟩

theorem product_layer (N : ℕ) :
    0 < Rj N 2 ↔ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ N = p+q*r := by
  rw [Rj, card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hlt,hprime,_,hlen⟩ := mem_filter.mp hp
    obtain ⟨q,r,hq,hr,hqr⟩ := SpectralChen.semiprime_iff_length.mpr hlen
    exact ⟨p,q,r,hprime,hq,hr,by rw [← hqr, Nat.add_sub_of_le (mem_range.mp hlt).le]⟩
  · rintro ⟨p,q,r,hp,hq,hr,rfl⟩
    have h₂ := hq.two_le.trans (Nat.le_mul_of_pos_right q hr.pos)
    refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨h₂,SpectralChen.semiprime_iff_length.mp ⟨q,r,hq,hr,rfl⟩⟩

theorem joint_layers (N : ℕ) :
    0 < Rj N 1 + Rj N 2 ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q) ∨
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ N = p+q*r := by
  rw [← binary_layer, ← product_layer]
  omega

end Second
