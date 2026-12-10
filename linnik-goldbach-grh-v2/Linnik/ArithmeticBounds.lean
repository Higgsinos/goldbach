import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite order counts and geometric bounds for binary powers -/

open scoped BigOperators

namespace Linnik

private theorem triangular_gap_sum (L e : ℝ) (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, (L - e * ((k : ℝ) + 1))) =
      2 * L * m - e * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih]
    ring

/-- Finite Romanov bound for the equally weighted off-diagonal gaps whose
positive gap size is divisible by `e`. The factor two counts both signs. -/
theorem romanov_order_count_le (L e : ℕ) (he : 0 < e) :
    2 * (∑ s ∈ (Finset.Ico 1 L).filter (fun s => e ∣ s), ((L : ℝ) - s)) ≤
      (L : ℝ) ^ 2 / e := by
  let m := (L - 1) / e
  have hsum :
      (∑ k ∈ Finset.range m, ((L : ℝ) - (e : ℝ) * ((k : ℝ) + 1))) =
        ∑ s ∈ (Finset.Ico 1 L).filter (fun s => e ∣ s), ((L : ℝ) - s) := by
    refine Finset.sum_bij (fun k _ => e * (k + 1)) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' : k + 1 ≤ m := Finset.mem_range.mp hk
      have hle := (Nat.le_div_iff_mul_le he).mp hk'
      rw [Nat.mul_comm] at hle
      have hpos : 0 < e * (k + 1) := by positivity
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, dvd_mul_right _ _⟩
    · intro a _ b _ hab
      have := Nat.mul_left_cancel he hab
      omega
    · intro s hs
      obtain ⟨hs, q, rfl⟩ := Finset.mem_filter.mp hs
      obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hs
      have hq : q ≠ 0 := by rintro rfl; simp at hpos
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      have hle : k + 1 ≤ m := (Nat.le_div_iff_mul_le he).mpr (by
        rw [Nat.mul_comm]
        change e * (k + 1) < L at hlt
        omega)
      exact ⟨k, Finset.mem_range.mpr hle, rfl⟩
    · intro k _
      push_cast
      rfl
  rw [← hsum, triangular_gap_sum, le_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)]
  have hrem := sq_nonneg ((L : ℝ) - (e : ℝ) * (m : ℝ))
  have hextra : 0 ≤ (e : ℝ) ^ 2 * (m : ℝ) := by positivity
  nlinarith only [hrem, hextra]

/-- The geometric identity for the powers with exponents `1` through `L`. -/
theorem sub_one_mul_shifted_geom_sum (r : ℝ) (L : ℕ) :
    (r - 1) * (∑ j ∈ Finset.range L, r ^ (j + 1)) = r ^ (L + 1) - r := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ r (L + 1)]
    ring

/-- The sum of the first `L` positive powers of two is at most `2 · 2^L`. -/
theorem dyadic_power_sum_le (L : ℕ) :
    (∑ j ∈ Finset.range L, (2 : ℝ) ^ (j + 1)) ≤ 2 * 2 ^ L := by
  have h := sub_one_mul_shifted_geom_sum 2 L
  rw [pow_succ (2 : ℝ) L] at h
  norm_num at h
  linarith

/-- Three times the sum of the first `L` positive powers of four is at most `4 · 4^L`. -/
theorem quartic_power_sum_le (L : ℕ) :
    3 * (∑ j ∈ Finset.range L, (4 : ℝ) ^ (j + 1)) ≤ 4 * 4 ^ L := by
  have h := sub_one_mul_shifted_geom_sum 4 L
  rw [pow_succ (4 : ℝ) L] at h
  norm_num at h
  linarith

private theorem fejer_power_sum_eq (r : ℝ) (L : ℕ) :
    (∑ j ∈ Finset.range (L - 2), (r ^ (j + 1) + r ^ (j + 2) + r ^ (j + 3)) / 3) =
      ((1 + r + r ^ 2) / 3) * (∑ j ∈ Finset.range (L - 2), r ^ (j + 1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show j + 2 = (j + 1) + 1 by omega, show j + 3 = (j + 1) + 2 by omega,
    pow_add r (j + 1) 1, pow_add r (j + 1) 2, pow_one]
  ring

/-- Fejér-weighted dyadic power sum, written as the sum of consecutive
three-term blocks of weight `1/3` each. -/
theorem fejer_dyadic_power_sum_le (L : ℕ) (hL : 2 ≤ L) :
    (∑ j ∈ Finset.range (L - 2), ((2 : ℝ) ^ (j + 1) + 2 ^ (j + 2) + 2 ^ (j + 3)) / 3) ≤
      (7 / 6 : ℝ) * 2 ^ L := by
  rw [fejer_power_sum_eq, show (2 : ℝ) ^ L = 2 ^ (L - 2) * 2 ^ 2 by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_add]]
  have h := dyadic_power_sum_le (L - 2)
  norm_num
  linarith

/-- Fejér-weighted power sum with base four, in the same block convention. -/
theorem fejer_quartic_power_sum_le (L : ℕ) (hL : 2 ≤ L) :
    (∑ j ∈ Finset.range (L - 2), ((4 : ℝ) ^ (j + 1) + 4 ^ (j + 2) + 4 ^ (j + 3)) / 3) ≤
      (7 / 12 : ℝ) * 4 ^ L := by
  rw [fejer_power_sum_eq, show (4 : ℝ) ^ L = 4 ^ (L - 2) * 4 ^ 2 by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_add]]
  have h := quartic_power_sum_le (L - 2)
  norm_num
  linarith

end Linnik
