import SpectralChen.Reflection.GlobalOrderedGridTail

/-! Explicit transfer for a shifted reciprocal mass on any real or rounded grid. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal

def epsilon (x : ℝ) :=
  (0.04*x+0.12)*exp (-x/2) + 1/exp x + 2/(exp x-2)

variable {a b : ℝ}

theorem epsilon_le (ha : 13 ≤ a) : epsilon a ≤ 0.001 := by
  obtain ⟨h₁,h₂,h₃⟩ := decay (stop_bounds.2.trans ha)
  have h : (439999:ℝ) ≤ exp a := (log_le_iff_le_exp (by norm_num)).mp (stop_bounds.2.trans ha)
  have h₄ : 2/(exp a-2) ≤ 2/439997 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  unfold epsilon
  linarith only [h₁,h₂,h₃,h₄]

theorem far (g : GRH) (ha : 13 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ log (b/a) + epsilon a + epsilon b := by
  have h₁ := envelope g (show start ≤ a by linarith [start_bounds.2]) hab s hs
  have hb : 2 < exp b := by linarith [add_one_le_exp b]
  have h₂ := double_tail (by linarith [add_one_le_exp a] : 2 < exp a)
    (exp_le_exp.mpr hab) s (fun p hp => (hs p hp).2)
  rw [sum_sub_distrib] at h₂
  unfold epsilon
  have h₃ : 0 < exp b-1 := by linarith
  have h₄ : 0 < exp b-2 := by linarith
  linarith only [h₁,h₂,exp_pos (-b/2),show 0 ≤ 1/exp b by positivity,
    show 0 ≤ 1/(exp b-1) by positivity,show 0 ≤ 2/(exp b-2) by positivity]

def rounded (R : ℕ) (a b : ℝ) := ⌈(R:ℝ)*(log (b/a)+epsilon a+epsilon b)⌉₊

theorem far_rounded (g : GRH) (ha : 13 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b)
    {R : ℕ} (hr : 0 < R) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (rounded R a b:ℝ)/R := by
  refine (far g ha hab s hs).trans ((le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr ?_)
  rw [mul_comm]
  exact Nat.le_ceil _

theorem far_compare (g : GRH) (ha : 13 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b)
    {R j u v : ℕ} (hr : 0 < R)
    (hj : (R:ℝ)*log (b/a) ≤ j) (hu : (R:ℝ)*epsilon a ≤ u) (hv : (R:ℝ)*epsilon b ≤ v) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ (↑(j+u+v:ℕ):ℝ)/R := by
  refine (far g ha hab s hs).trans ((le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr ?_)
  push_cast
  linarith only [hj,hu,hv]

end SpectralChen.Intervals.Rows.Ordered.Grid
