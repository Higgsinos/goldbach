import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Logarithmic estimates for divisor moments

The polynomial fourth moment needs only the second moment of the
divisor function. We give a common elementary estimate for all
nonnegative integral powers.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd,hnz⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hnz
    exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,
      Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, rfl⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem convolution_bound (H : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2) ≤
      (∑ n ∈ Icc 1 H, f n)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hmem : ∀ {n d : ℕ}, n ∈ Icc 1 H → d ∈ n.divisors → d ∈ Icc 1 H := by
    intro n d hn hd'
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd')).trans
      (mem_Icc.mp hn).2⟩
  rw [← sum_biUnion hd, sq, sum_mul_sum, ← sum_product (f := fun x : ℕ × ℕ => f x.1 * f x.2)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg (hf _) (hf _))
  intro x hx
  obtain ⟨n,hn,hd'⟩ := mem_biUnion.mp hx
  exact mem_product.mpr ⟨hmem hn (Nat.fst_mem_divisors_of_mem_antidiagonal hd'),
    hmem hn (Nat.snd_mem_divisors_of_mem_antidiagonal hd')⟩

theorem tau_harmonic (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k / n) ≤ (1 + Real.log H)^(2^k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log H
  | succ k ih =>
    let f (n : ℕ) := tau n ^ k / n
    have hf (n : ℕ) : 0 ≤ f n := div_nonneg (pow_nonneg (tau_nonneg n) _) (by positivity)
    calc
      _ ≤ ∑ n ∈ Icc 1 H, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 := by
        refine sum_le_sum fun n _ => ?_
        rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * f b)]
        calc
          _ = ∑ _ ∈ n.divisors, tau n ^ k / n := by
            rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm _ (tau n), mul_div_assoc]
            rfl
          _ ≤ _ := by
            refine sum_le_sum fun d hd => ?_
            unfold f
            rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
              ← mul_pow]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg n)
              (by simpa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
                using tau_mul d (n/d)) k) (by positivity)
      _ ≤ _ := by
        rw [pow_succ 2, pow_mul]
        exact (convolution_bound H f hf).trans
          (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2)

theorem tau_moment (H k : ℕ) :
    (∑ n ∈ Icc 1 H, tau n ^ k) ≤ H * (1 + Real.log H)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic H k) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hn).2)
    (pow_nonneg (tau_nonneg n) _)

end SpectralChen.LargeSieve