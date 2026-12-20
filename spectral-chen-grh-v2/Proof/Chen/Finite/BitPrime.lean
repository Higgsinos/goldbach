import Chen.Finite.BitSound
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

/-! The masks require only a one-sided primality test. A composite
entry has a smallest divisor not exceeding 1100. -/
namespace SignedReflection.FiniteBits
variable {p n : ℕ}

theorem captures (hp : p.Prime) (hle : p ≤ 1100) : p ∈ moduli := by
  rw [moduli,List.mem_filter,possible,Bool.and_eq_true,List.all_eq_true]
  refine ⟨List.mem_range.mpr (by omega),decide_eq_true hp.two_le,?_⟩
  intro d _
  apply decide_eq_true
  rintro ⟨hd,hl⟩ h
  rcases (Nat.dvd_prime hp).mp h with h|h <;> omega

theorem clean (hn : n ≤ bound) (h : candidates.testBit n = true) :
    (3:ℕ).testBit n = false ∧ (combine strike moduli).testBit n = false := by
  have hh : ((1 <<< (bound+1))-1:ℕ).testBit n = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [candidates,Nat.testBit_xor,hh,bad,Nat.testBit_or] at h
  simp only [Bool.true_xor,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  exact h

theorem prime (hn : n ≤ bound) (h : candidates.testBit n = true) : n.Prime := by
  obtain ⟨h₀,h₁⟩ := clean hn h
  have hmin : 2 ≤ n := by
    change (2^2-1:ℕ).testBit n = false at h₀
    rw [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at h₀
    omega
  by_contra h'
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl := Nat.minFac_sq_le_self (by omega : 0 < n) h'
  have hp' := hp.two_le
  have hm : n.minFac ≤ 1100 := by
    unfold bound at hn
    by_contra! he
    nlinarith
  have hd : n.minFac < n := by nlinarith
  have he := excluded hp.pos (Nat.minFac_dvd n) hd hn
  have hx := (found strike moduli (n:=n)).mpr ⟨n.minFac,captures hp hm,he⟩
  rw [h₁] at hx
  contradiction

theorem hit {a N : ℕ} (b : Block) (hb : blockOK a b = true)
    (ha : a ≤ N) (hm : N ≤ bound) (he : Even N) (hea : a%2=0) :
    ∃ p, b.lo ≤ p ∧ p ≤ b.hi ∧ p < N ∧ p.Prime ∧ (N-p).Prime := by
  have he' : N%2=0 := by obtain ⟨k,hk⟩ := he; omega
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := witness b a hb ha hm he' hea
  have hp := prime (h₃.trans hm) h₄
  have hq := prime ((Nat.sub_le _ _).trans hm) h₅
  exact ⟨p,h₁,h₂,by have := hq.two_le; omega,hp,hq⟩

#print axioms prime
#print axioms hit
end SignedReflection.FiniteBits
