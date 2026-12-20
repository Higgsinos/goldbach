import Second.Flow.Support
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product factorization of the full physical trace. -/
lemma trace_factorized (r : ι → ℝ) (F : ι → Bool → ℝ) :
    trace r (fun s => ∏ p, F p (s p)) =
      ∏ p, ∑ b : Bool, weight r p b * F p b := by
  rw [Fintype.prod_sum]
  unfold trace
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib]

lemma trace_one (r : ι → ℝ) (hr : ∀ p, 0 < r p) :
    trace r (fun _ => 1) = 1 := by
  simpa only [Finset.prod_const_one, mul_one, local_trace_one r _ (hr _)] using
    trace_factorized r (fun _ _ => 1)

lemma trace_mono (r : ι → ℝ) (hr : ∀ p, 0 < r p) (F G : State ι → ℝ)
    (h : ∀ s, F s ≤ G s) : trace r F ≤ trace r G := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (h s)
  exact Finset.prod_nonneg (fun p _ => (local_weight_pos r p (hr p) (s p)).le)

lemma trace_const (r : ι → ℝ) (hr : ∀ p, 0 < r p) (C : ℝ) : trace r (fun _ => C) = C := by
  have h := trace_mul_const r (fun _ => 1) C
  simpa [trace_one r hr] using h

lemma abs_trace_le (r : ι → ℝ) (hr : ∀ p, 0 < r p) (F : State ι → ℝ) {K : ℝ}
    (hF : ∀ s, |F s| ≤ K) : |trace r F| ≤ K := by
  unfold trace
  calc
    _ ≤ ∑ s : State ι, |(∏ p, weight r p (s p)) * F s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : State ι, (∏ p, weight r p (s p)) * K := by
      apply Finset.sum_le_sum
      intro s _
      have hpos : 0 ≤ ∏ p, weight r p (s p) := Finset.prod_nonneg (fun p _ => (local_weight_pos r p (hr p) (s p)).le)
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hF s) hpos
    _ = K := trace_const r hr K

lemma eig_abs_le_one (r : ι → ℝ) (p : ι) (hr : 1 ≤ r p) (b : Bool) :
    |eig r p b| ≤ 1 := by
  have hr' : 0 < r p := by linarith
  cases b
  · simp only [eig, Bool.false_eq_true, ite_false, abs_of_pos (inv_pos.mpr hr')]
    exact inv_le_one_of_one_le₀ hr
  · simp [eig]

lemma observable_abs_le (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (C : Finset ι → ℝ)
    (R : Finset ι) (a : ι → ℝ) (ha : InAmplitude (fun _ => 1) a) (s : State ι) :
    |observable r C R a s| ≤ ∑ A ∈ (Finset.univ : Finset ι).powerset, |C A| := by
  unfold observable
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro A _
  by_cases h : R ⊆ A
  · simp only [h, ite_true, abs_mul, Finset.abs_prod]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply Finset.prod_le_one₀ (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    intro q _
    rw [abs_of_nonneg (ha q).1]
    exact mul_le_one₀ (ha q).2 (abs_nonneg _) (eig_abs_le_one r q (hr q) (s q))
  · simp [h]

/-- Every centered support problem in a bounded amplitude box is finite. -/
lemma support_uniform (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (H η c D x β σ : ℝ)
    (hD : 0 ≤ D) (hσ : |σ| ≤ 1) (C : Finset ι → ℝ) (a : ι → ℝ) (ha : ∀ p, a p ≤ 1) :
    SupportBound r H η c D x β σ C a
      ((D+1)*(∑ A ∈ (Finset.univ : Finset ι).powerset, |C A|)) := by
  have hr' : ∀ p, 0 < r p := fun p => lt_of_lt_of_le zero_lt_one (hr p)
  let K := ∑ A ∈ (Finset.univ : Finset ι).powerset, |C A|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  intro S hS R a' ha'
  have hU : ∀ s, |observable r C R a' s| ≤ K := fun s =>
    observable_abs_le r hr C R a' (fun p => ⟨(ha' p).1, (ha' p).2.trans (ha p)⟩) s
  have hcent : |centered r S (observable r C R a')| ≤ (D+1)*K := by
    apply abs_trace_le r hr'
    intro s
    rw [abs_mul]
    have hs : |S s - 1| ≤ D+1 := by
      rw [abs_le]
      constructor <;> linarith [(hS.1 s).1, (hS.1 s).2]
    exact mul_le_mul hs (hU s) (abs_nonneg _) (by positivity)
  calc
    _ ≤ |σ * centered r S (observable r C R a')| := le_abs_self _
    _ ≤ (D+1)*K := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans hcent

/-- A uniform negative price from the spectral lower bound and trace upper bound. -/
lemma negative_cap (r : ι → ℝ) (hr : ∀ p, 0 < r p) (S U : State ι → ℝ)
    {D ε C : ℝ} (hS : ∀ s, 0 ≤ S s ∧ S s ≤ D) (he : 0 ≤ ε)
    (hU : ∀ s, -ε ≤ U s) (htr : trace r U ≤ C) :
    -centered r S U ≤ C + D*ε := by
  have h1 : trace r (fun s => -D*ε) ≤ trace r (fun s => S s * U s) := by
    apply trace_mono r hr
    intro s
    have h := mul_le_mul_of_nonneg_left (hU s) (hS s).1
    have h' := mul_le_mul_of_nonneg_right (hS s).2 he
    nlinarith
  rw [trace_const r hr] at h1
  have heq : centered r S U = trace r (fun s => S s * U s) - trace r U := by
    unfold centered
    rw [← trace_sub]
    apply congrArg (trace r)
    funext s
    ring
  rw [heq]
  linarith

end
end Second.Flow

