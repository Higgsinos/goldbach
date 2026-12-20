import Second.Early.ActualPrice

/-! Exact mark data for a prime and its square.
The full external character average is evaluated at the actual power. -/
noncomputable section
namespace Second.Early
open Finset Real
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic
open Second.Rows.ActualDensity Second.Flow
open scoped Classical

theorem primePower_conditions {N q a : ℕ} {Z : ℝ} (hq : q.Prime)
    (ha : 1 ≤ a) (hZ : Z < log q) (hN : ¬q ∣ N) :
    0 < q^a ∧ (∀ p ∈ (q^a).primeFactors,Z < log p) ∧
      N.Coprime (q^a) ∧ (q^a).primeFactors.card ≤ 2 := by
  have he := Nat.primeFactors_prime_pow (by omega : a ≠ 0) hq
  refine ⟨pow_pos hq.pos _,?_,((hq.coprime_iff_not_dvd.mpr hN).symm.pow_right _),?_⟩
  · rw [he]
    intro p hp
    rw [mem_singleton.mp hp]
    exact hZ
  · simp [he]

theorem primePower_totient_lower {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    q-1 ≤ (q^a).totient := by
  rw [Nat.totient_prime_pow hq (by omega)]
  exact Nat.le_mul_of_pos_left _ (pow_pos hq.pos _)

theorem primePower_lower {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) : q ≤ q^a := by
  simpa using Nat.pow_le_pow_right hq.pos ha

theorem primePower_coprime_small {q a : ℕ} (hq : q.Prime) {n : ℕ}
    (hn : 0 < n) (hn' : n < q) : n.Coprime (q^a) := by
  apply Nat.Coprime.pow_right
  exact ((hq.coprime_iff_not_dvd).mpr (fun hd => (Nat.le_of_dvd hn hd).not_gt hn')).symm

theorem mark45_conditions {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hlarge : 59 ≤ q) :
    59 ≤ q^a ∧ 58 ≤ (q^a).totient ∧ ∀ n ∈ Mark.small,n.Coprime (q^a) := by
  refine ⟨hlarge.trans (primePower_lower hq ha),?_,?_⟩
  · have h := primePower_totient_lower hq ha
    omega
  · intro n hn
    have hh := mem_Icc.mp hn
    exact primePower_coprime_small hq (by omega) (by omega)

theorem mark03_conditions {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hlarge : 13 ≤ q) :
    13 ≤ q^a ∧ 12 ≤ (q^a).totient ∧ ∀ n ∈ Mark.small,n.Coprime (q^a) := by
  refine ⟨hlarge.trans (primePower_lower hq ha),?_,?_⟩
  · have h := primePower_totient_lower hq ha
    omega
  · intro n hn
    have hh := mem_Icc.mp hn
    exact primePower_coprime_small hq (by omega) (by omega)

theorem mark02_conditions {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hlarge : 11 ≤ q) :
    11 ≤ q^a ∧ 10 ≤ (q^a).totient ∧ ∀ n ∈ Mark.Early.tiny,n.Coprime (q^a) := by
  refine ⟨hlarge.trans (primePower_lower hq ha),?_,?_⟩
  · have h := primePower_totient_lower hq ha
    omega
  · intro n hn
    have hh := mem_Icc.mp hn
    exact primePower_coprime_small hq (by omega) (by omega)

end Second.Early

