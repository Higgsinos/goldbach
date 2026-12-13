import SpectralChen.MellinLocal
import Mathlib.Data.Nat.Factorization.Basic

/-! # Uniform control of the primes dividing a moving modulus -/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

theorem log_budget {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

def cost (N : ℕ) :=
  (∑ p ∈ N.primeFactors, Real.log p ^ 2 / p) / Real.log N

theorem cost_nonneg (N : ℕ) : 0 ≤ cost N :=
  div_nonneg (Finset.sum_nonneg (by intros; positivity)) (Real.log_natCast_nonneg N)

theorem cost_limit : Tendsto cost atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlog.eventually (gt_mem_nhds (half_pos hε)))
  let f (p : ℕ) : ℝ := Real.log p ^ 2 / p
  let F (p : ℕ) := if p < K then f p else 0
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hF (p : ℕ) : 0 ≤ F p := by unfold F; split; exact hf p; exact le_rfl
  let C := ∑ p ∈ Finset.range K, F p
  have hC : Tendsto (fun N : ℕ => C/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 1] with N hN hn
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg N)]
  apply (div_lt_iff₀ hL).mpr
  calc
    _ ≤ ∑ p ∈ N.primeFactors, (F p + ε/2 * Real.log p) := by
      apply Finset.sum_le_sum
      intro p _
      change f p ≤ _
      unfold F
      split
      · exact le_add_of_nonneg_right (mul_nonneg (half_pos hε).le (Real.log_natCast_nonneg p))
      · rename_i ht
        rw [zero_add]
        calc
          _ = Real.log p / p * Real.log p := by unfold f; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hK p (not_lt.mp ht)).le (Real.log_natCast_nonneg _)
    _ ≤ C + ε/2 * Real.log N := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (log_budget (by omega)) (half_pos hε).le)
      have he : ∑ p ∈ N.primeFactors, F p =
          ∑ p ∈ N.primeFactors.filter (· < K), F p :=
        (Finset.sum_subset (Finset.filter_subset _ _) (by
          intro p hp ht
          simp [F,show ¬p<K from fun h => ht (Finset.mem_filter.mpr ⟨hp,h⟩)])).symm
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun p _ _ => hF p)
    _ < _ := by linarith [(div_lt_iff₀ hL).mp hN]

end SpectralChen.Mellin
