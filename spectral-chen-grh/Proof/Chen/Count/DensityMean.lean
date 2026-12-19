import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A first moment bound for a finite Euler product, using only factorials
and the elementary Chebyshev bound for the logarithm of the primorial. -/
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

private lemma log_factorial (n : ℕ) (hn : 16 ≤ n) :
    log (n.factorial : ℝ) ≤ n * log n - 0.5 * n := by
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := sum_log_le (x := n) (by linarith)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h₁
  have h₂ := log_le_sub_one_of_pos (show 0 < (n : ℝ)/4 by linarith)
  rw [log_div (by linarith) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow] at h₂
  norm_num at h₂
  linarith only [h₁, h₂, h, log_two_lt_d9]

private lemma log_primes (s : Finset ℕ) (n : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, log p ≤ 1.5 * n := by
  have h := Chebyshev.theta_le_log4_mul_x (x := n) (by positivity)
  unfold Chebyshev.theta at h
  rw [Nat.floor_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (h.trans ?_)
  · intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).1.pos,(hs p hp).2⟩, (hs p hp).1⟩
  · intro p _ _
    exact log_natCast_nonneg _
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]

private lemma prime_share (p n : ℕ) (hp : Nat.Prime p) :
    n * (log p / (p+1)) ≤ ((n.factorial.factorization p : ℝ) * log p) + log p := by
  have hd : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using (single_le_sum (f := fun i : ℕ => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
  have hlo : n ≤ p * (n / p + 1) := by
    rw [mul_add, mul_one]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp.pos
    omega
  have hreal : (n:ℝ) ≤ p * ((n.factorial.factorization p : ℝ) + 1) := by
    exact_mod_cast hlo.trans (Nat.mul_le_mul_left p (Nat.add_le_add_right hd 1))
  rw [← add_one_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h' : (n:ℝ) ≤ (p+1) * ((n.factorial.factorization p : ℝ) + 1) := by
    linarith only [hreal, Nat.cast_nonneg (α := ℝ) (n.factorial.factorization p)]
  linarith only [mul_le_mul_of_nonneg_right h' (log_natCast_nonneg p)]

private lemma log_part (s : Finset ℕ) (n : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, (n.factorial.factorization p : ℝ) * log p ≤ log (n.factorial : ℝ) := by
  have eq := congrArg (fun k : ℕ => log k) (Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero)
  rw [Nat.cast_prod, log_prod] at eq
  · simp only [Nat.cast_pow, log_pow] at eq
    rw [eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1,
        Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2, n.factorial_ne_zero⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero

theorem mean_bound (s : Finset ℕ) (t : ℝ) (ht : 4 ≤ t)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ exp t) :
    ∑ p ∈ s, log p / (p+1) ≤ t + 1 := by
  let n := ⌊exp t⌋₊
  have hn : 16 ≤ n := by
    apply Nat.le_floor
    norm_num
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 16)).mp
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
    linarith only [ht, log_two_lt_d9]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n :=
    fun p hp => ⟨(hs p hp).1, Nat.le_floor (hs p hp).2⟩
  have hlog : log n ≤ t :=
    (log_le_iff_le_exp hn').mpr (Nat.floor_le (exp_pos _).le)
  have h := sum_le_sum (s := s) (fun p hp => prime_share p n (hs p hp).1)
  rw [← mul_sum, sum_add_distrib] at h
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h, log_part s n hs', log_primes s n hs', log_factorial n hn,
    mul_le_mul_of_nonneg_left hlog hn'.le]

end SignedReflection.Packets.Quantitative.LocalProduct
