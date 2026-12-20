import SpectralChen.Prime.GlobalWindowDeletion

/-! Deleting all prime powers based at a finite set of primes. For a fixed
base the last power costs at most log(p)/4. The earlier powers cost at most
log(p)/(p-1), by a geometric sum. The alternative bound log(N)/4 follows
from the sum of the von Mangoldt function over divisors of one power. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset ArithmeticFunction
open scoped Classical

variable {N n p f : ℕ}

def starWeight (N : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  if n.minFac ∈ E then 0 else vonWeight N n

def starQ (N : ℕ) (E : Finset ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ n ∈ range N, (starWeight N E n : ℂ) * χ n

theorem starWeight_pow (N : ℕ) (E : Finset ℕ) (hp : p.Prime)
    {k : ℕ} (hk : k ≠ 0) :
    starWeight N E (p^k) = if p ∈ E then 0 else vonWeight N (p^k) := by
  rw [starWeight, Nat.pow_minFac hk, hp.minFac_eq]

def chainMass (N p : ℕ) : ℝ :=
  ∑ n ∈ range N, if n.minFac = p then vonWeight N n else 0

private theorem chain_cover (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, vonWeight N n := by
  let s := (range N).filter fun n => n.minFac = p ∧ IsPrimePow n
  have hpow := Nat.pow_log_le_self p hN.ne'
  have hs : s ⊆ (p ^ Nat.log p N).divisors := by
    intro n hn
    obtain ⟨hr, hm, hpp⟩ := mem_filter.mp hn
    have he := hpp.minFac_pow_factorization_eq
    rw [hm] at he
    have he' : p ^ n.factorization p ≤ N := he.le.trans (mem_range.mp hr).le
    exact Nat.mem_divisors.mpr ⟨he ▸ (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt he')),
      pow_ne_zero _ hp.ne_zero⟩
  calc
    _ = ∑ n ∈ s, vonWeight N n := by
      unfold chainMass s
      rw [sum_filter]
      refine sum_congr rfl (fun n _ => ?_)
      by_cases h : IsPrimePow n
      · simp [h]
      · simp [h, vonWeight, vonMangoldt_eq_zero_iff.mpr h]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => ?_)
      have hn' := (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.mem_divisors.mp hn).1).trans hpow
      rcases hn'.eq_or_lt with rfl | h
      · simp [vonWeight, kernel, div_self (show (n:ℝ) ≠ 0 by positivity)]
      · exact von_nonneg h

private theorem kernel_cap (N n : ℕ) : kernel N n ≤ 1/4 := by
  unfold kernel
  nlinarith only [sq_nonneg ((n:ℝ)/N-1/2)]

theorem chainMass_log (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ Real.log N / 4 := by
  have hpow := Nat.pow_log_le_self p hN.ne'
  calc
    _ ≤ _ := chain_cover hN hp
    _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n * (1/4) := sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (kernel_cap N n) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul, vonMangoldt_sum]
      have hlog := Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p N) :
        (0:ℝ) < (↑(p^Nat.log p N : ℕ) : ℝ)) (by exact_mod_cast hpow :
          (↑(p^Nat.log p N : ℕ) : ℝ) ≤ N)
      linarith only [hlog]

private theorem power_cap (k : ℕ) (hp : p.Prime) :
    Λ (p^k) ≤ Real.log p := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, vonMangoldt_apply_one]
    exact Real.log_natCast_nonneg _
  · rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]

theorem chainMass_geometric (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ Real.log p * (1/4 + 1/((p:ℝ)-1)) := by
  let m := Nat.log p N
  have hpow : (p:ℝ)^m ≤ N := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hpr : (0:ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hg : (∑ k ∈ range m, (p:ℝ)^k)/N ≤ 1/((p:ℝ)-1) := by
    rw [div_le_div_iff₀ hn hpr, geom_sum_mul]
    linarith only [hpow]
  have hprev : (∑ k ∈ range m, vonWeight N (p^k)) ≤ Real.log p * (1/((p:ℝ)-1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (Real.log_natCast_nonneg p))
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_le_sum (fun k _ => ?_)
    rw [← div_eq_mul_inv]
    have hk : kernel N (p^k) ≤ (p:ℝ)^k / N := by
      rw [kernel, Nat.cast_pow]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    exact (mul_le_mul_of_nonneg_left hk vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (power_cap k hp) (by positivity))
  have hlast : vonWeight N (p^m) ≤ Real.log p * (1/4) :=
    (mul_le_mul_of_nonneg_left (kernel_cap N (p^m)) vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (power_cap m hp) (by norm_num))
  apply le_trans (chain_cover hN hp)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, mul_add, add_comm]
  exact add_le_add hlast hprev

theorem starQ_cost (N : ℕ) (E : Finset ℕ) (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ ∑ p ∈ E, chainMass N p := by
  unfold starQ Q chainMass
  rw [← sum_sub_distrib, sum_comm (s := E)]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun n hn => ?_
  rw [sum_ite_eq, starWeight]
  by_cases h : n.minFac ∈ E
  · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (von_nonneg (mem_range.mp hn))]
    exact mul_le_of_le_one_right (von_nonneg (mem_range.mp hn)) (χ.norm_le_one _)
  · simp [h]

theorem starQ_log (hN : 0 < N) {E : Finset ℕ} (hE : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ E.card * Real.log N / 4 := by
  refine (starQ_cost N E χ).trans ?_
  have h := sum_le_sum (s := E) fun p hp => chainMass_log hN (hE p hp)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc] at h
  exact h

theorem starQ_geometric (hN : 0 < N) {E : Finset ℕ} (hE : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ ∑ p ∈ E, Real.log p * (1/4 + 1/((p:ℝ)-1)) :=
  (starQ_cost N E χ).trans (sum_le_sum fun p hp => chainMass_geometric hN (hE p hp))

end SpectralChen.Intervals.Rows.Quadratic
