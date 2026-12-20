import Second.Frequencies.Kernel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp

/-! # Two distinct factors at a common progression

The test is applied to the actual product modulus before expanding any
of the three Fourier modes. The centered row weights can have either sign. -/

noncomputable section
namespace Second.Frequencies
open Finset Real

def signal (P : Finset ℕ) (t : ℕ → ℝ) (m : ℕ) : ℝ :=
  pairEnergy (P.filter fun q => q ∣ m) (fun _ => 1) t

def progression (S : Finset ℕ) (f : ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ a ∈ S, if d ∣ N-a then f a else 0

theorem signal_expansion (P : Finset ℕ) (t : ℕ → ℝ) (m : ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) :
    signal P t m =
      (∑ q ∈ P, ∑ r ∈ P, if q*r ∣ m then skew (t q - t r)^2 else 0)/2 := by
  unfold signal pairEnergy
  simp only [sum_filter, one_mul]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have hx := sum_ite_irrel (q ∣ m) P
    (fun a => if a ∣ m then skew (t q-t a)^2 else 0) (fun _ => (0 : ℝ))
  rw [sum_const_zero] at hx
  rw [← hx]
  refine sum_congr rfl fun r hr => ?_
  by_cases he : q = r
  · simp [he,skew_zero]
  · have hc : Nat.Coprime q r := (Nat.coprime_primes (hp q hq) (hp r hr)).mpr he
    have hv : q*r ∣ m ↔ q ∣ m ∧ r ∣ m :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp [hv,ite_and]

theorem signal_nonneg (P : Finset ℕ) (t : ℕ → ℝ) (m : ℕ) : 0 ≤ signal P t m := by
  unfold signal pairEnergy
  positivity

theorem signal_dimension (P : Finset ℕ) (t : ℕ → ℝ) (m : ℕ)
    (h : (P.filter fun q => q ∣ m).card ≤ 12) :
    signal P t m ≤ 37/108*12^2 :=
  pairEnergy_dimension _ t h

theorem signal_swap (P S : Finset ℕ) (t f : ℕ → ℝ) (N : ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) :
    ∑ a ∈ S, f a * signal P t (N-a) =
      (∑ q ∈ P, ∑ r ∈ P, progression S f N (q*r) * skew (t q-t r)^2)/2 := by
  simp only [signal_expansion P t _ hp, ← mul_div_assoc, mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [progression,sum_mul]
  exact sum_congr rfl fun a _ => by split <;> simp

/-- A lower progression estimate is needed only for distinct primes.
No modulus q² is present in the diagonal. -/
theorem signal_lower (P S : Finset ℕ) (t f w : ℕ → ℝ) (N : ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) {b : ℝ}
    (hl : ∀ q ∈ P, ∀ r ∈ P, q ≠ r → b * (w q*w r) ≤ progression S f N (q*r)) :
    b * pairEnergy P w t ≤ ∑ a ∈ S, f a * signal P t (N-a) := by
  rw [signal_swap P S t f N hp, pairEnergy, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  by_cases he : q = r
  · simp [he,skew_zero]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl q hq r hr he) (sq_nonneg _)

/-- Arithmetic lower bound on distinct physical product roots with a
three-mode measurement. Removing prime powers costs just one global error. -/
theorem signal_three_modes (P S : Finset ℕ) (t f w : ℕ → ℝ) (N : ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) {b a e z : ℝ}
    (hb : 0 ≤ b)
    (hl : ∀ q ∈ P, ∀ r ∈ P, q ≠ r → b * (w q*w r) ≤ progression S f N (q*r))
    (ha : 0 ≤ a) (hz : a ≤ ∑ i ∈ P, w i)
    (h1 : power P w t 1 ≤ 0.060^2) (h2 : power P w t 2 ≤ 0.102^2)
    (h3 : power P w t 3 ≤ 0.144^2)
    (he : ∑ p ∈ S, f p * signal P t (N-p) ≤ z + e) :
    b*((37/54*a^2 - 4/9*0.060^2 - 2/9*0.102^2 - 1/54*0.144^2)/2) - e ≤ z := by
  apply sub_le_iff_le_add.mpr
  exact (mul_le_mul_of_nonneg_left
    (pairEnergy_lower P w t ha hz h1 h2 h3) hb).trans
    ((signal_lower P S t f w N hp hl).trans he)

theorem signal_cost_abs (P S : Finset ℕ) (t f : ℕ → ℝ) (N : ℕ)
    (hc : ∀ p ∈ S, (P.filter fun q => q ∣ N-p).card ≤ 12) :
    |∑ p ∈ S, f p * signal P t (N-p)| ≤ 50 * ∑ p ∈ S, |f p| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul, abs_of_nonneg (signal_nonneg _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((signal_dimension P t _ (hc p hp)).trans (by norm_num)) (abs_nonneg _)

end Second.Frequencies

