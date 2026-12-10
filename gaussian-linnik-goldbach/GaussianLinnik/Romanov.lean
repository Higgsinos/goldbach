import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two finite inequalities for the multiplicative-order averages in the
Gaussian and imaginary quadratic arguments. -/

open scoped BigOperators

namespace GaussianLinnik

/-- In an interval of length `L`, the number of powers hitting a fixed
unit class is at most `L / orderOf u + 1`. The initial exponent is arbitrary. -/
theorem count_power_hits_le {G : Type*} [Group G] [DecidableEq G]
    (u target : G) (b L : ℕ) :
    ((Finset.range L).filter (fun j => u^(b+j) = target)).card ≤ L / orderOf u + 1 := by
  let s := (Finset.range L).filter (fun j => u^(b+j) = target)
  let d := orderOf u
  change s.card ≤ L / d + 1
  rw [← Finset.card_range (L / d + 1)]
  refine Finset.card_le_card_of_injOn (fun j => j / d) ?_ ?_
  · intro j hj
    have hjL := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hjL.le))
  · intro j hj k hk hquot
    change j / d = k / d at hquot
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    have hpow := hj'.trans hk'.symm
    rw [pow_add, pow_add] at hpow
    have hmod : j % d = k % d := pow_inj_mod.mp (mul_left_cancel hpow)
    calc
      j = j % d + d * (j / d) := (Nat.mod_add_div j d).symm
      _ = k % d + d * (k / d) := by rw [hmod, hquot]
      _ = k := Nat.mod_add_div k d

/-- The weighted count of distinct pairs with a positive gap divisible
by the period, counting both orders and multiplying by the period. -/
theorem triangular_period_bound (L d : ℝ) (m : ℕ) :
    2 * d * (∑ j ∈ Finset.range m, (L - d * ((j : ℝ) + 1))) ≤ L^2 := by
  have hsum (n : ℕ) :
      2 * (∑ j ∈ Finset.range n, (L - d * ((j : ℝ) + 1))) =
        2 * L * n - d * n * ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
        ring
  calc
    2 * d * (∑ j ∈ Finset.range m, (L - d * ((j : ℝ) + 1))) =
        d * (2 * (∑ j ∈ Finset.range m, (L - d * ((j : ℝ) + 1)))) := by ring
    _ = L^2 - (L - d*m)^2 - d^2 * m := by rw [hsum]; ring
    _ ≤ L^2 := by
      exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))).trans
        (sub_le_self _ (sq_nonneg _))

end GaussianLinnik
