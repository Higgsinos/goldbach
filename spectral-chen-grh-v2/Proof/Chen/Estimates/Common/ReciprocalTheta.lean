import Chen.Estimates.Common.Reciprocal

/-! A two-sided estimate for θ with arbitrary factors of N deleted.
The range log t ≥ 400 makes both the higher powers and these factors
small on the same scale. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset
open scoped ArithmeticFunction

def thetaWeight (N p : ℕ) : ℝ := if p.Prime ∧ ¬ p ∣ N then log p else 0
def thetaN (N : ℕ) (x : ℝ) := ∑ p ∈ Icc 0 ⌊x⌋₊, thetaWeight N p

variable {N : ℕ} {x u : ℝ}
set_option maxHeartbeats 600000

lemma theta_eq (N : ℕ) (x : ℝ) :
    thetaN N x = ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N), log p := by
  rw [thetaN,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),sum_filter]
  simp [thetaWeight]

lemma theta_delete (N : ℕ) (h : N ≠ 0) (x : ℝ) :
    thetaN N x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ thetaN N x + log N := by
  let s := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have he : Chebyshev.theta x =
      thetaN N x + ∑ p ∈ s with p ∣ N, log p := by
    rw [theta_eq, show (Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
      s.filter (fun p => ¬ p ∣ N) by simp [s,filter_filter], add_comm]
    exact (sum_filter_add_sum_filter_not s (fun p => p ∣ N) (fun p => log p)).symm
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg (fun p _ => log_natCast_nonneg p))
  · apply add_le_add_right
    have hs : s.filter (fun p => p ∣ N) ⊆ N.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,h⟩
    have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd N)
    have hp : 0 < ∏ p ∈ N.primeFactors, (p:ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    have hl := log_le_log hp (by rw [← Nat.cast_prod]; exact_mod_cast ht : ∏ p ∈ N.primeFactors, (p:ℝ) ≤ N)
    rw [log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)] at hl
    exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans hl

lemma theta_bounds_nat (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 400 ≤ u) (hN : log N ≤ 12*u) :
    0.999999 * exp u ≤ thetaN N (exp u) ∧ thetaN N (exp u) ≤ 1.000001 * exp u := by
  have he : (10:ℝ)^12 ≤ exp (400/2) := calc
    _ ≤ (2.7:ℝ)^30 := by norm_num
    _ ≤ (exp 1)^30 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(30:ℕ)*1) := (exp_nat_mul 1 30).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 400 ≤ 0.00000001 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00000025 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete N hn.ne' (exp u)
  have h₆ : 400 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,hN,exp_pos u]

lemma theta_bounds (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 400 ≤ u) (hN : log N ≤ 12*u) (hx : exp u ≤ x) :
    0.999999 * x ≤ thetaN N x ∧ thetaN N x ≤ 1.000001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_bounds_nat g N hn (hu.trans hlog) (by linarith)

end SignedReflection.Reciprocal
