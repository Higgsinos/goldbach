import Mathlib.Data.Nat.Prime.Basic

/-! The two alternatives of the ordinary Chen problem. No primality
condition is imposed on the product itself, and repeated factors are allowed. -/

namespace SpectralChen

def Partner (m : ℕ) : Prop := m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r

def Represents (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < N ∧ Partner (N - p)

def EventuallyChen : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Represents N

def GlobalChen : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → Represents N

theorem represents_iff {N : ℕ} : Represents N ↔
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q * r) := by
  constructor
  · rintro ⟨p, hp, hpn, h | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, .inl ⟨_, h, by omega⟩⟩
    · exact ⟨p, hp, .inr ⟨q, r, hq, hr, by omega⟩⟩
  · rintro ⟨p, hp, ⟨q, hq, h⟩ | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, by have := hq.pos; omega, .inl (by simpa [h] using hq)⟩
    · have hpos := Nat.mul_pos hq.pos hr.pos
      exact ⟨p, hp, by omega, .inr ⟨q, r, hq, hr, by omega⟩⟩

end SpectralChen
