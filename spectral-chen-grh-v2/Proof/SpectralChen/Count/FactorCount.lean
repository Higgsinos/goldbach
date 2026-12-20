import SpectralChen.Count.Basic
import Mathlib.Data.Nat.Factors

namespace SpectralChen

theorem prime_iff_length {n : ℕ} : n.Prime ↔ n.primeFactorsList.length = 1 := by
  refine ⟨fun hp => by simp [Nat.primeFactorsList_prime hp], fun h => ?_⟩
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hp' := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [hp])
  have he : p = n := by simpa [hp] using Nat.prod_primeFactorsList hn
  exact he ▸ hp'

theorem semiprime_iff_length {n : ℕ} :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r) ↔ n.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    simpa [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] using
      (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
  · intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    obtain ⟨q, r, he⟩ : ∃ q r, n.primeFactorsList = [q, r] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two n.primeFactorsList h⟩
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      by simpa [he] using (Nat.prod_primeFactorsList hn).symm⟩

theorem partner_iff_length {n : ℕ} (hn : 1 < n) :
    Partner n ↔ n.primeFactorsList.length ≤ 2 := by
  rw [Partner, prime_iff_length, semiprime_iff_length]
  have he := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  omega

end SpectralChen
