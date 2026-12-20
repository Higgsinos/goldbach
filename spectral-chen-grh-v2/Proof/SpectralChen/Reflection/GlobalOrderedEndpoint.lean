import SpectralChen.Reflection.GlobalOrderedLattice

/-! A telescoping estimate suffices for the discarded endpoint in (F1).
This does not require estimates of the density of primes. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real

private def factors (N n : ℕ) :=
  ∏ p ∈ (range (n+1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

private theorem factors_lower (N n : ℕ) (h : 2 ≤ n) :
    1 ≤ ((n:ℝ)-1) * factors N n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [factors,prod_filter,prod_range_succ]
  | succ n hn ih =>
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0:ℝ) < n := by linarith
    have hf : 0 ≤ factors N n := by
      exact nonneg_of_mul_nonneg_right (zero_le_one.trans ih) (by linarith)
    have he : factors N (n+1) = factors N n *
        (if (n+1).Prime ∧ 3 ≤ n+1 ∧ ¬ n+1 ∣ N then 1 - 1 / (n:ℝ) else 1) := by
      simp only [factors,prod_filter,prod_range_succ _ (n+1),Nat.cast_add,Nat.cast_one,
        add_sub_cancel_right]
    rw [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    split
    · refine ih.trans_eq ?_
      field_simp
    rw [mul_one]
    exact ih.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hf)

theorem weak_survival (N : ℕ) {z : ℝ} (hz : 2 ≤ z) : 1 ≤ z * V N z := by
  have h : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa)
  exact (factors_lower N _ h).trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (Nat.floor_le (by linarith))) (V_pos N z).le)

variable (c : Cell) {N : ℕ} {ξ a M : ℝ}

theorem discarded (ha : 106 ≤ a) (hb : c.b ≤ 4600)
    (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) (N : ℕ) :
    6*c.b*exp (ξ-a) / V N c.z ≤ 1/10^9 := by
  have he : exp (ξ-a+c.Z) ≤ 1 / (2:ℝ)^70 := by
    have hl : (2:ℝ)^70 ≤ exp (-(ξ-a+c.Z)) := by
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      refine (pow_le_pow_left₀ (by norm_num) h2 70).trans ?_
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      norm_num
      linarith
    rw [exp_neg, ← one_div] at hl
    rw [le_div_iff₀ (exp_pos _),mul_comm] at hl
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^70)).mpr hl
  rw [exp_add] at he
  have hc : 6*c.b*exp (ξ-a)*c.z ≤ 1/10^9 := by
    rw [mul_assoc,z]
    exact (mul_le_mul (by linarith : 6*c.b ≤ 6*4600) he (by positivity)
      (by norm_num)).trans (by norm_num)
  rw [div_le_iff₀ (V_pos N c.z)]
  apply le_of_mul_le_mul_right _ (show 0 < c.z from exp_pos _)
  rw [mul_assoc _ (V N c.z),mul_comm (V N c.z)]
  exact hc.trans (le_mul_of_one_le_right (by norm_num) (weak_survival N hz))

theorem F1_finite (hn : 4 ≤ N) (ha : 106 ≤ a) (ha' : a ≤ log N) (hl : log N ≤ c.b)
    (hb : c.b ≤ 4600) (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5) (hM : 0 < M) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^9 + M*c.μ N M (avoid N (exp ξ)) / V N c.z :=
  (c.F1 hn ha' hl hM ξ).trans (add_le_add (c.discarded ha hb hz hZ hx N) le_rfl)

/-- The actual normalized mass on the right of (F1) substitutes into the
row inequality. No hypothesis on the triple debit occurs here. -/
theorem P1_F1 (hn : 4 ≤ N) (ha : 106 ≤ a) (ha' : a ≤ log N) (hl : log N ≤ c.b)
    (hb : c.b ≤ 4600) (hz : 2 ≤ c.z) (hZ : c.Z ≤ a/10) (hx : ξ ≤ a/5)
    (hcut : c.b ≤ c.Z + 3*c.Y) (hM : 0 < M) :
    S .first N c.z 1 - debit .first N c.z c.y -
      (1/10^9 + M*c.μ N M (avoid N (exp ξ)) / V N c.z) * B .first N c.z ≤
        representationWeight .first N c.z := by
  have h₁ : 0 ≤ c.Z := one_le_exp_iff.mp (by change 1 ≤ c.z; linarith)
  have h := comparison (w := .first) (cutoffs_of_log hn h₁ c.zy (hl.trans hcut))
  have ht := (div_le_iff₀ (B_pos hn .first c.z)).mp
    (c.F1_finite hn ha ha' hl hb hz hZ hx hM)
  refine (sub_le_sub_left ht _).trans ?_
  simpa only [z,y,Rows.correction,reduceCtorEq,ite_false,add_zero] using h

end SpectralChen.Intervals.Rows.Ordered.Cell
