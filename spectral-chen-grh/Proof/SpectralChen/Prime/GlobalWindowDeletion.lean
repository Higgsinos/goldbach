import SpectralChen.Prime.GlobalWindowAverage

/-! The cost of removing the powers based at primes of the modulus.
The full Mangoldt sum is an upper estimate for a prime progression. -/

noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset ArithmeticFunction
open scoped Classical

variable {N n d : ℕ}

theorem kernel_bounds (hn : n < N) : 0 ≤ kernel N n ∧ kernel N n ≤ 1/4 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall : (n:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hn.le)
  unfold kernel
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hsmall),
    by nlinarith only [sq_nonneg ((n : ℝ)/N-1/2)]⟩

theorem von_nonneg (hn : n < N) : 0 ≤ vonWeight N n :=
  mul_nonneg vonMangoldt_nonneg (kernel_bounds hn).1

theorem von_prime (hp : n.Prime) :
    vonWeight N n = weight .quadratic N n := by
  rw [vonWeight,vonMangoldt_apply_prime hp,kernel,weight,mul_assoc]

theorem prime_le (N d : ℕ) : progression N ∅ d ≤ ap N d (vonWeight N) := by
  rw [← ap_prime,ap,ap]
  refine sum_le_sum fun n hn => ?_
  by_cases hd : d ∣ N-n
  · rw [ite_eq_left hd,ite_eq_left hd,primeSample]
    split
    · rename_i ht
      exact (von_prime (mem_rows.mp (mem_filter.mp ht).1).2.1).ge
    · exact von_nonneg (mem_range.mp hn)
  · simp [hd]

def exponentLimit (N : ℕ) := ⌊2*Real.log N⌋₊

theorem chain_divisor (hd : 0 < d) (hn : n < N) (hb : ¬ n.Coprime d)
    (hp : IsPrimePow n) : n ∈ (d^exponentLimit N).divisors := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hpd : p ∣ d := by
    by_contra h
    exact hb ((hprime.coprime_iff_not_dvd.mpr h).pow_left k)
  have hL : (1:ℝ)/2 ≤ Real.log p := by
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hprime.two_le : (2:ℝ) ≤ p)
    linarith only [hm,Real.log_two_gt_d9]
  have hN := Real.log_le_log (by exact_mod_cast pow_pos hprime.pos k : (0:ℝ) < (↑(p^k : ℕ) : ℝ))
    (by exact_mod_cast hn.le : (↑(p^k : ℕ) : ℝ) ≤ N)
  rw [Nat.cast_pow,Real.log_pow] at hN
  have hlim : k ≤ exponentLimit N := Nat.le_floor (by
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k),hN])
  exact Nat.mem_divisors.mpr ⟨dvd_trans (pow_dvd_pow_of_dvd hpd k) (pow_dvd_pow d hlim),
    pow_ne_zero _ hd.ne'⟩

theorem modulus_cost (hd : 0 < d) (N : ℕ) :
    changeCost N d (vonWeight N) ≤ (Real.log N * Real.log d)/2 := by
  let s := (range N).filter (fun n => ¬ n.Coprime d ∧ IsPrimePow n)
  have hs : s ⊆ (d^exponentLimit N).divisors := by
    intro n h
    obtain ⟨hn,hb,hp⟩ := mem_filter.mp h
    exact chain_divisor hd (mem_range.mp hn) hb hp
  calc
    _ ≤ ∑ n ∈ s, Λ n * (1/4) := by
      unfold changeCost s
      rw [sum_filter]
      refine sum_le_sum fun n hn => ?_
      rw [sub_self,abs_zero,zero_add,abs_of_nonneg (von_nonneg (mem_range.mp hn))]
      by_cases hc : n.Coprime d
      · rw [ite_eq_left hc,ite_eq_right (fun h => h.1 hc)]
      · by_cases hp : IsPrimePow n
        · simp only [hc,hp,not_false_eq_true,true_and,ite_false,ite_true,vonWeight]
          exact mul_le_mul_of_nonneg_left (kernel_bounds (mem_range.mp hn)).2 vonMangoldt_nonneg
        · simp [hp,hc,vonWeight,vonMangoldt_eq_zero_iff.mpr hp]
    _ ≤ ∑ n ∈ (d^exponentLimit N).divisors, Λ n * (1/4) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by norm_num)
    _ = ((exponentLimit N:ℝ) * Real.log d) * (1/4) := by
      rw [← sum_mul, vonMangoldt_sum,Nat.cast_pow,Real.log_pow]
    _ ≤ _ := by
      have he : (exponentLimit N : ℝ) ≤ 2*Real.log N :=
        Nat.floor_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N))
      linarith only [mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg d)]

end SpectralChen.Intervals.Rows.Quadratic
#print axioms SpectralChen.Intervals.Rows.Quadratic.modulus_cost
