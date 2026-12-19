import Chen.Estimates.Common.Reciprocal

/-! Changing the reciprocal from p to p-1 costs an integer telescoping tail. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Finset Real

variable {u v : ℝ}

theorem reciprocal_tail {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, a ≤ (p:ℝ)-1 ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ s, (1/((p:ℝ)-1) - 1/(p:ℝ))) ≤ 1/a - 1/b := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hb)
  | insert p s hm ih =>
    obtain ⟨h₁,h₂⟩ := hs p (mem_insert_self _ _)
    have h₃ : 0 < (p:ℝ) := by linarith
    have h₄ : ∀ n ∈ s, a ≤ (n:ℝ)-1 ∧ (n:ℝ) ≤ (p:ℝ)-1 := fun n hn =>
      ⟨(hs n (mem_insert_of_mem hn)).1, le_sub_iff_add_le.mpr (by exact_mod_cast hm n hn)⟩
    rw [sum_insert (fun h => (hm p h).false)]
    linarith only [ih h₁ h₄, one_div_le_one_div_of_le h₃ h₂]

theorem endpoint_small (hu : 200 ≤ u) :
    u * exp (-u/2) ≤ 1/10^26 := by
  have hx : (10:ℝ)^27 ≤ exp (2*u/5) := calc
    _ ≤ (2.7:ℝ)^80 := by norm_num
    _ ≤ (exp 1)^80 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(80:ℕ)*1) := (exp_nat_mul 1 80).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  have hl : u/10 ≤ exp (u/10) := by linarith only [add_one_le_exp (u/10)]
  have hm := mul_le_mul hx hl (by linarith) (exp_pos _).le
  rw [← exp_add,show 2*u/5 + u/10 = u/2 by ring] at hm
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [hm]

theorem t2_shift (g : GRH) (hu : 200 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (v/u) + 1/10^24 := by
  have he : 2 ≤ exp u := by linarith only [hu,add_one_le_exp u]
  have he' : exp u ≤ exp v := exp_le_exp.mpr huv
  have hr := reciprocal_tail (by positivity : 0 < exp u/2) (show exp u/2 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1], (hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  have hl : 1/(exp u/2) ≤ u * exp (-u/2) := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos u).le,
      exp_le_exp.mpr (show u/2 ≤ u by linarith),exp_pos u]
  linarith only [hr, hl, endpoint_small hu, endpoint_small (hu.trans huv),
    t2 g (by linarith) huv s hs, show 0 ≤ 1 / exp v by positivity]

theorem t2_minus_one (g : GRH) (hu : 400 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (v/u) + 1/1000000000000 := by
  linarith only [t2_shift g (by linarith) huv s hs]

#print axioms t2_shift
end SignedReflection.Reciprocal
