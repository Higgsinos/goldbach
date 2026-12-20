import Chen.Estimates.Common.Reciprocal

/-! # A two-sided estimate for the Mellin mass

The first and second summatory transforms enter with opposite endpoint signs.
The lower bound follows by reflecting the integrated kernel about its pole term. -/

noncomputable section
namespace Second.Frequencies
open Real Finset MeasureTheory
open SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction

set_option maxHeartbeats 1000000
variable {a b u v : ℝ}

theorem lower_integral (g : GRH) (ha : 1 < a) (hl : 9.7 ≤ log a) (hab : a ≤ b) :
    M b - M a - 0.12 / √a ≤ J a b := by
  have ht : ∀ t ∈ Set.Icc a b, 9.7 ≤ log t :=
    fun _ hx => hl.trans (log_le_log (by linarith) hx.1)
  let W := fun x => R x - 2 * M x + G x*x^2
  have hi : (∫ t in Set.Ioc a b, -(H t * first t)) ≤ W b - W a := by
    apply integral_le_diff (V := fun x => D x - H x * x^2) hab (intH ha).neg
    · have hc : Continuous (fun t : ℝ => t^2) := by fun_prop
      exact (contD ha).sub ((contH ha).mul hc.continuousOn)
    · intro t hx
      have ht' := ha.trans_le hx.1
      convert ((derivR ht').sub ((derivM ht').const_mul 2)).add
        ((derivG ht').mul ((hasDerivAt_id' t).pow 2)) using 1
      simp only [Pi.pow_apply]
      ring
    · intro t hx
      have h₀ : 0 < t := by linarith [hx.1]
      have h₁ := ht t hx
      have hH : 0 ≤ H t := by
        have : 0 < log t := by linarith
        unfold H
        positivity
      have he := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g h₀ h₁)).1 hH
      change -(H t * first t) ≤ D t - H t * t^2
      linarith only [he,H_cap h₀ (show 9 ≤ log t by linarith)]
  rw [integral_neg] at hi
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hb := hl.trans (log_le_log hx hab)
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hx hl)).2 (posG ha).le
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hy hb)).1 (posG (ha.trans_le hab)).le
  rw [abel_two ha hab]
  dsimp only [W,R] at hi
  have c₁ := G_cap hx (show 9 ≤ log a by linarith)
  have c₂ := G_cap hy (show 9 ≤ log b by linarith)
  simp only [div_eq_mul_inv] at hi c₁ c₂ ⊢
  linarith only [hi,e₁,e₂,c₁,c₂,show 0 ≤ (√b)⁻¹ by positivity]

theorem edge_abs (g : GRH) (hu : 9 ≤ u) :
    |F (exp u) * psi (exp u) - 1/u| ≤ 0.04 * (u * exp (-u/2)) := by
  have hu₀ : 0 < u := by linarith
  have he : exp u = exp (u/2)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-u/2) = (exp (u/2))⁻¹ := by rw [neg_div, exp_neg]
  have h := abs_le.mp (psi_error g hu)
  rw [he] at h
  rw [F, log_exp, he, hn,abs_le]
  constructor
  · field_simp
    linarith only [h.1, show 0 ≤ exp (u/2)*u^2 by positivity]
  · field_simp
    linarith only [h.2, show 0 ≤ exp (u/2)*u^2 by positivity]

theorem edge_decreasing (hu : 2 ≤ u) (huv : u ≤ v) :
    v * exp (-v/2) ≤ u * exp (-u/2) := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp ((v-u)/2))
    (show 0 ≤ u by linarith)
  have h : v ≤ u * exp ((v-u)/2) := by
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr huv)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-v/2)).le
  rwa [mul_assoc,← exp_add,show (v-u)/2 + -v/2 = -u/2 by ring] at h'

theorem exp_half_bound (hu : 9.875 ≤ u) : exp (-u/2) ≤ 0.00718 := by
  have he : 128 * (1 + (0.085:ℝ)/16)^16 ≤ exp (u/2) := by
    calc
      _ ≤ exp (7*log 2) * (exp (0.085/16))^16 := by
        rw [show (7:ℝ)=↑(7:ℕ) by norm_num, exp_nat_mul, exp_log (by norm_num)]
        apply mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp ((0.085:ℝ)/16)]) _)
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← exp_nat_mul,← exp_add,exp_le_exp]
        push_cast
        linarith only [hu,log_two_lt_d9]
  rw [neg_div, exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  exact le_trans (by norm_num) he

/-- Inclusive upper endpoint and open lower endpoint, before deletion of
powers and prime factors of N. -/
theorem mellin_discrepancy (g : GRH) (hu : 9.875 ≤ u) (huv : u ≤ v) :
    |(∑ m ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊, F m * Λ m) - log (v/u)| ≤ 0.0066 := by
  have hu' : 9.7 ≤ u := by linarith
  have ha := one_lt_exp_iff.mpr (show 0 < u by linarith)
  have hl : 9.7 ≤ log (exp u) := by simpa using hu'
  have h₁ := lower_integral g ha hl (exp_le_exp.mpr huv)
  have h₂ := integral_refined g ha hl (exp_le_exp.mpr huv)
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,← exp_neg,← neg_div] at h₁ h₂
  have ea := abs_le.mp (edge_abs g (show 9 ≤ u by linarith))
  have eb := abs_le.mp (edge_abs g (show 9 ≤ v by linarith))
  have h₃ := edge_decreasing (show 2 ≤ u by linarith) huv
  have h₄ := edge_decreasing (by norm_num : (2:ℝ) ≤ 9.875) hu
  have h₅ := exp_half_bound (le_refl (9.875 : ℝ))
  have h₆ := exp_half_bound hu
  rw [abel_one ha (exp_le_exp.mpr huv), log_div (by linarith) (by linarith),abs_le]
  constructor <;> linarith only [ea.1,ea.2,eb.1,eb.2,h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms mellin_discrepancy
end Second.Frequencies

