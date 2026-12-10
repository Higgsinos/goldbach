import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Linnik.Splitting

/-!
# Binary bridge and representation predicates

The bridge is proved for all three exponents in one argument. Its
small-number input is the published binary Goldbach verification.
-/

namespace Linnik

def baseBound : ℕ := 4 * 10 ^ 18
def bridgeUnit : ℕ := 2 ^ 61
def bridgeEnd (r : ℕ) : ℕ := baseBound + (2 ^ (r + 1) - 2) * bridgeUnit

def powerSum (ks : List ℕ) : ℕ := (ks.map fun j => 2 ^ j).sum

def ExactRepresentation (r N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    ∃ ks : List ℕ, ks.length = r ∧ (∀ j ∈ ks, 1 ≤ j) ∧ N = p + q + powerSum ks

def BoundedRepresentation (r N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    ∃ ks : List ℕ, ks.length ≤ r ∧ (∀ j ∈ ks, 1 ≤ j) ∧ N = p + q + powerSum ks

def EmpiricalGoldbachBase : Prop :=
  ∀ N : ℕ, 4 ≤ N → N ≤ baseBound → Even N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q

def PowerSplitting : Prop :=
  ∀ (r : ℕ) (ks : List ℕ), (∀ j ∈ ks, 1 ≤ j) → ks.length ≤ r →
    2 * r ≤ powerSum ks →
    ∃ ts : List ℕ, ts.length = r ∧ (∀ j ∈ ts, 1 ≤ j) ∧ powerSum ts = powerSum ks

theorem exact_implies_bounded {r N : ℕ} (H : ExactRepresentation r N) :
    BoundedRepresentation r N := by
  obtain ⟨p, q, hp, hq, ks, hlen, hpos, hsum⟩ := H
  exact ⟨p, q, hp, hq, ks, hlen.le, hpos, hsum⟩

theorem binary_expansion_below (b n : ℕ) (H : n < 2 ^ b) :
    ∃ ks : List ℕ, powerSum ks = n ∧ ks.length ≤ b ∧
      (n < 2 ^ b - 1 → ks.length < b) := by
  induction b generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at H
    subst n
    exact ⟨[], rfl, by simp, by simp⟩
  | succ b ih =>
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
      rw [pow_succ, Nat.mul_two]
    by_cases hn : n < 2 ^ b
    · obtain ⟨ks, heq, hlen, _⟩ := ih n hn
      exact ⟨ks, heq, by omega, fun _ => by omega⟩
    · have hsmall : n - 2 ^ b < 2 ^ b := by rw [hpow] at H; omega
      obtain ⟨ks, heq, hlen, hstrict⟩ := ih (n - 2 ^ b) hsmall
      refine ⟨b :: ks, ?_, by simp; omega, ?_⟩
      · change 2 ^ b + powerSum ks = n
        omega
      · intro hs
        have ht : n - 2 ^ b < 2 ^ b - 1 := by rw [hpow] at hs; omega
        have := hstrict ht
        simpa using Nat.succ_lt_succ this

theorem powerSum_shift (k : ℕ) (ks : List ℕ) :
    powerSum (ks.map fun j => j + k) = powerSum ks * 2 ^ k := by
  induction ks with
  | nil => simp [powerSum]
  | cons j js ih =>
    change 2 ^ (j + k) + powerSum (js.map fun i => i + k) =
      (2 ^ j + powerSum js) * 2 ^ k
    rw [ih, pow_add, Nat.add_mul]

private theorem shiftChoice {N P : ℕ} (hu : 0 < P) (hN : baseBound < N) :
    ∃ m : ℕ, 0 < m ∧ N - baseBound ≤ m * P ∧
      m * P < N - baseBound + P := by
  let a := N - baseBound - 1
  let m := a / P + 1
  have hq : a / P * P + a % P = a :=
    Nat.div_add_mod' _ _
  have hr := Nat.mod_lt a hu
  have hm : m * P = a / P * P + P := by
    dsimp [m]
    rw [Nat.add_mul, Nat.one_mul]
  have htotal : m * P + a % P = a + P := by
    rw [hm]
    omega
  have ha : a + 1 = N - baseBound := by dsimp [a]; omega
  refine ⟨m, Nat.succ_pos _, ?_, ?_⟩
  · exact Nat.le_of_add_le_add_right (calc
      N - baseBound + a % P = a + (a % P + 1) := by omega
      _ ≤ a + P := Nat.add_le_add_left (Nat.succ_le_of_lt hr) a
      _ = m * P + a % P := htotal.symm)
  · rw [← ha]
    calc
      m * P ≤ m * P + a % P := Nat.le_add_right _ _
      _ = a + P := htotal
      _ < (a + 1) + P := Nat.add_lt_add_right (Nat.lt_succ_self a) P

/-- The general bridge, with power-splitting fact separated from the division argument. -/
theorem binary_bridge_of_splitting (split : PowerSplitting) (base : EmpiricalGoldbachBase)
    {r N : ℕ} (hr : r ≤ 61) (hN : 2 * r + 4 ≤ N) (he : Even N)
    (hEnd : N ≤ bridgeEnd r) : ExactRepresentation r N := by
  by_cases hlow : N ≤ baseBound + 2 * r
  · have hEven : Even (N - 2 * r) :=
      even_iff_two_dvd.mpr (Nat.dvd_sub he.two_dvd (dvd_mul_right 2 r))
    obtain ⟨p, q, hp, hq, hEq⟩ :=
      base (N - 2 * r) (by omega) (by omega) hEven
    refine ⟨p, q, hp, hq, List.replicate r 1, by simp, ?_, ?_⟩
    · intro k hk
      have := List.eq_of_mem_replicate hk
      omega
    · have hs : powerSum (List.replicate r 1) = 2 * r := by
        simp [powerSum, Nat.mul_comm]
      rw [hs]
      omega
  · have hu : 0 < bridgeUnit := by norm_num [bridgeUnit]
    obtain ⟨m, hm, hEnough, hOvershoot⟩ := shiftChoice hu (by omega : baseBound < N)
    have hSize : bridgeUnit + 4 ≤ baseBound := by norm_num [bridgeUnit, baseBound]
    have hRest : 4 ≤ N - m * bridgeUnit := by omega
    have hRestB : N - m * bridgeUnit ≤ baseBound := by omega
    have hDivP : 2 ∣ bridgeUnit := by decide
    have hEven : Even (N - m * bridgeUnit) :=
      even_iff_two_dvd.mpr (Nat.dvd_sub he.two_dvd (dvd_mul_of_dvd_right hDivP m))
    obtain ⟨p, q, hp, hq, hEq⟩ := base _ hRest hRestB hEven
    have htop : m ≤ 2 ^ (r + 1) - 2 := by
      apply Nat.le_of_lt_succ
      apply (Nat.mul_lt_mul_right hu).mp
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
      unfold bridgeEnd at hEnd
      omega
    have hPow : 2 ≤ 2 ^ (r + 1) := by
      rw [pow_succ]
      have h : 0 < (2 : ℕ) ^ r := pow_pos (by decide) _
      omega
    obtain ⟨ks, hsum, _, hlen⟩ :=
      binary_expansion_below (r + 1) m (by omega)
    let ws := ks.map fun j => j + 61
    have hWsum : powerSum ws = m * bridgeUnit := by
      change powerSum (ks.map fun j => j + 61) = m * 2 ^ 61
      rw [powerSum_shift, hsum]
    have hWpos : ∀ j ∈ ws, 1 ≤ j := by
      simp only [ws, List.mem_map]
      intro j hj
      obtain ⟨k, _, rfl⟩ := hj
      omega
    have hWlen : ws.length ≤ r := by
      have hs : ks.length < r + 1 := hlen (by omega)
      simpa [ws] using Nat.le_of_lt_succ hs
    have hWsize : 2 * r ≤ powerSum ws := by
      rw [hWsum]
      have h₁ := Nat.mul_le_mul_right bridgeUnit (show 1 ≤ m from hm)
      have h₂ : 122 ≤ bridgeUnit := by norm_num [bridgeUnit]
      simp only [Nat.one_mul] at h₁
      omega
    obtain ⟨ts, htlen, htpos, htsum⟩ := split r ws hWpos hWlen hWsize
    exact ⟨p, q, hp, hq, ts, htlen, htpos, by rw [htsum, hWsum]; omega⟩

/-- The small even values in an at-most theorem use an empty list of powers. -/
theorem bounded_of_binary (base : EmpiricalGoldbachBase)
    {r N : ℕ} (h4 : 4 ≤ N) (hB : N ≤ baseBound) (he : Even N) :
    BoundedRepresentation r N := by
  obtain ⟨p, q, hp, hq, hEq⟩ := base N h4 hB he
  exact ⟨p, q, hp, hq, [], by simp, by simp, by simpa [powerSum] using hEq⟩

theorem power_splitting : PowerSplitting := by
  intro r ks hpos hlen hsum
  obtain ⟨ts, htpos, htlen, htsum⟩ := exists_powTwo_split hpos hlen hsum
  exact ⟨ts, htlen, htpos, htsum⟩

theorem binary_bridge (base : EmpiricalGoldbachBase)
    {r N : ℕ} (hr : r ≤ 61) (hN : 2 * r + 4 ≤ N) (he : Even N)
    (hEnd : N ≤ bridgeEnd r) : ExactRepresentation r N :=
  binary_bridge_of_splitting power_splitting base hr hN he hEnd

end Linnik
