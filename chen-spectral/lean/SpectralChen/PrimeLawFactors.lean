import SpectralChen.PrimeSampling

/-!
# Cost of excluding primes dividing the sampled modulus and prefix

Both losses are controlled by the logarithm of the radical. For
the reciprocal weight we separate primes at the square root of
the logarithm.
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {N d : ℕ}

theorem factor_log (hd : 1 ≤ d) (hd' : d ≤ N) :
    (∑ p ∈ (N*d).primeFactors, log p) ≤ 2*log N := by
  have hN : 0 < N := hd.trans hd'
  have hp : 0 < d := hd
  have hf (p : ℕ) (h : p ∈ (N*d).primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod (fun p h => (hf p h).ne')]
  refine (log_le_log (prod_pos hf) ?_).trans_eq
    (by rw [log_pow,Nat.cast_ofNat] : log ((N:ℝ)^2) = _)
  rw [← Nat.cast_prod]
  have hl : N*d ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hd'
  exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hN hp) (Nat.prod_primeFactors_dvd (N*d))).trans hl

theorem factor_card (hd : 1 ≤ d) (hd' : d ≤ N) :
    ((N*d).primeFactors.card:ℝ) ≤ 2*log N/log 2 := by
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  refine le_trans ?_ (factor_log hd hd')
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => log_le_log (by norm_num)
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)

theorem bias_nonneg (p : ℕ) : 0 ≤ bias p :=
  div_nonneg (log_natCast_nonneg _) (by positivity)

theorem factor_bias (hN : 1 < N) (hd : 1 ≤ d) (hd' : d ≤ N) :
    (∑ p ∈ (N*d).primeFactors, bias p) ≤ 3*√(log N) := by
  let s := (N*d).primeFactors
  let L := √(log N)
  have hL : 0 < L := sqrt_pos.mpr (log_pos (by exact_mod_cast hN))
  have hs : L^2 = log N := sq_sqrt (log_natCast_nonneg N)
  calc
    _ ≤ ∑ p ∈ s, ((if (p:ℝ) ≤ L then (1:ℝ) else 0) + log p/L) := by
      refine sum_le_sum fun p hp => ?_
      have h : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      unfold bias
      split
      · apply le_add_of_le_of_nonneg _ (div_nonneg (log_natCast_nonneg _) hL.le)
        rw [div_le_iff₀ h,one_mul]
        linarith [log_le_sub_one_of_pos h]
      · rw [zero_add]
        exact div_le_div_of_nonneg_left (log_natCast_nonneg _) hL (by linarith)
    _ ≤ L+2*log N/L := by
      rw [sum_add_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      refine add_le_add ?_ (div_le_div_of_nonneg_right (factor_log hd hd') hL.le)
      have hu : s.filter (fun p : ℕ => (p:ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
        intro p hp
        obtain ⟨hp,ht⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,Nat.le_floor ht⟩
      exact (Nat.cast_le.mpr (card_le_card hu)).trans (by simpa using Nat.floor_le hL.le)
    _ = 3*L := by rw [← hs]; field_simp; ring

theorem primesTo_eq (N d : ℕ) (X : ℝ) :
    primesTo N d X = (Nat.primesLE ⌊X⌋₊).filter (fun p => p.Coprime (N*d)) := by
  ext p
  simp only [primesTo,mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩,fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩⟩

theorem excluded_subset (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    Nat.primesLE ⌊X⌋₊ \ primesTo N d X ⊆ (N*d).primeFactors := by
  rw [primesTo_eq]
  intro p hp
  obtain ⟨hp,h⟩ := mem_sdiff.mp hp
  have h₁ := (Nat.mem_primesLE.mp hp).2
  have h₂ : ¬p.Coprime (N*d) := fun ht => h (mem_filter.mpr ⟨hp,ht⟩)
  exact Nat.mem_primeFactors.mpr ⟨h₁,not_not.mp (h₁.coprime_iff_not_dvd.not.mp h₂),
    Nat.mul_ne_zero (by omega) (by omega)⟩

theorem excluded_bias (hN : 1 < N) (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    |(∑ p ∈ Nat.primesLE ⌊X⌋₊, bias p) - accum N d X| ≤ 3*√(log N) := by
  have hu : primesTo N d X ⊆ Nat.primesLE ⌊X⌋₊ := by rw [primesTo_eq]; exact filter_subset _ _
  rw [accum,← sum_sdiff_eq_sub hu,abs_of_nonneg (sum_nonneg fun i _ => bias_nonneg i)]
  exact (sum_le_sum_of_subset_of_nonneg (excluded_subset hd hd' X)
    (fun i _ _ => bias_nonneg i)).trans (factor_bias hN hd hd')

end SpectralChen.Sampling