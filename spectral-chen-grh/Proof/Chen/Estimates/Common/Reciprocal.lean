import Chen.Estimates.Common.ReciprocalAbel

/-! Closed endpoint reciprocal-prime inequalities (T2) and (Z3).
The allowance for one prime at the left endpoint uses the gap between
1/(8π) ≤ 0.0398 and 1/25. -/
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset MeasureTheory
open scoped ArithmeticFunction

variable {a b u v : ℝ}
set_option maxHeartbeats 800000

lemma integral_uniform (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) :
    J (exp u) (exp v) ≤ (1+rel u)*M (exp v) - (1+rel u)*M (exp u) := by
  have ha : 1 < exp u := one_lt_exp_iff.mpr (by linarith)
  apply integral_le_diff (V := fun t => (1+rel u) * (G t * t))
    (W := fun t => (1+rel u) * M t) (exp_le_exp.mpr huv) (intG ha)
    (continuousOn_const.mul ((contG ha).mul (continuousOn_id' _)))
  · exact fun _ ht => (derivM (ha.trans_le ht.1)).const_mul _
  · intro t ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (psi_uniform g hu ht.1) (posG (ha.trans_le ht.1)).le

lemma integral_refined (g : GRH) (ha : 1 < a) (hl : 9.7 ≤ log a) (hab : a ≤ b) :
    J a b ≤ M b - M a + 0.12 / √a := by
  have ht : ∀ t ∈ Set.Icc a b, 9.7 ≤ log t :=
    fun _ hx => hl.trans (log_le_log (by linarith) hx.1)
  have hi : (∫ t in Set.Ioc a b, H t * first t) ≤ R b - R a := by
    refine integral_le_diff hab (intH ha) (contD ha)
      (fun _ hx => derivR (ha.trans_le hx.1)) ?_
    intro t hx
    have h₀ : 0 < t := by linarith [hx.1]
    have h₁ := ht t hx
    have hH : 0 ≤ H t := by
      have : 0 < log t := by linarith
      unfold H
      positivity
    have h₂ := (abs_le.mp (first_error g h₀ h₁)).2
    apply le_trans _ (H_cap h₀ (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith only [h₂]) hH
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hb := hl.trans (log_le_log hx hab)
  have e₁ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hx hl)).1 (posG ha).le
  have e₂ := mul_le_mul_of_nonneg_left (abs_le.mp (first_error g hy hb)).2 (posG (ha.trans_le hab)).le
  rw [abel_two ha hab]
  unfold R at hi
  have c₁ := G_cap hx (by linarith)
  have c₂ := G_cap hy (by linarith)
  simp only [div_eq_mul_inv] at hi c₁ c₂ ⊢
  linarith only [hi,e₁,e₂,c₁,c₂,show 0 ≤ (√b)⁻¹ by positivity]

lemma primes_to_psi (_hu : 9.7 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ 1/exp u + (∑ n ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊, F n * Λ n) := by
  let m := ⌊exp u⌋₊
  let w := fun p : ℕ => if p = m then 1/exp u else F p * Λ p
  have hsub : s ⊆ Icc m ⌊exp v⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.cast_le.mp ((Nat.floor_le (exp_pos u).le).trans (hs p hp).2.1),
      Nat.le_floor (hs p hp).2.2⟩
  calc
    _ ≤ ∑ p ∈ s, w p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpr, h₁, -⟩ := hs p hp
      unfold w
      split
      · exact one_div_le_one_div_of_le (exp_pos _) h₁
      · have hl : 0 < log p := log_pos (by exact_mod_cast hpr.one_lt)
        have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
        rw [F, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        field_simp
        exact le_rfl
    _ ≤ ∑ p ∈ Icc m ⌊exp v⌋₊, w p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      unfold w F
      split
      · positivity
      · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
          (log_natCast_nonneg _))) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.floor_mono (exp_le_exp.mpr huv))]
      have hw : w m = 1 / exp u := by simp [w]
      rw [hw]
      exact congrArg (fun t => 1 / exp u + t) (sum_congr rfl fun p hp =>
        ite_eq_right (mem_Ioc.mp hp).1.ne')

lemma endpoint (g : GRH) (hu : 15 ≤ u) :
    1 / exp u + 1/u - u * exp (-u/2) / 25 ≤ F (exp u) * psi (exp u) ∧
    F (exp u) * psi (exp u) ≤ 1/u + u * exp (-u/2) / 25 := by
  have hu₀ : 0 < u := by linarith
  have he : exp u = exp (u/2)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-u/2) = (exp (u/2))⁻¹ := by rw [neg_div, exp_neg]
  have h := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  rw [he] at h
  have e : 1 ≤ 0.0002 * exp (u/2) * u :=
    by linarith only [mul_le_mul (exp_large hu) hu (by norm_num) (exp_pos _).le]
  rw [F, log_exp, he, hn]
  constructor
  · field_simp
    nlinarith only [h.1, mul_le_mul_of_nonneg_right e hu₀.le]
  · field_simp
    linarith only [h.2, show 0 ≤ exp (u/2)*u^2 by positivity]

theorem t2 (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.12*(u*exp (-u/2) + v*exp (-v/2)) := by
  have ha := one_lt_exp_iff.mpr (show 0 < u by linarith)
  have hv : 0 < v := by linarith
  have hi := integral_refined g ha (by rw [log_exp]; linarith) (exp_le_exp.mpr huv)
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,← exp_neg,← neg_div] at hi
  apply le_trans (primes_to_psi (by linarith) huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' (by linarith)]
  linarith only [hi, (endpoint g hu).1, (endpoint g (hu.trans huv)).2,
    mul_le_mul_of_nonneg_right hu (exp_pos (-u/2)).le,
    mul_pos hv (exp_pos (-v/2)), exp_pos (-u/2)]

theorem z3 (g : GRH) (hu : 15 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (1 + rel u)*log (v/u) + 2*rel u/u := by
  have hu₀ : 0 < u := by linarith
  have hv := hu₀.trans_le huv
  have ha := one_lt_exp_iff.mpr hu₀
  have hi := integral_uniform g hu huv
  rw [M,M,log_exp,log_exp] at hi
  have hb : F (exp v) * psi (exp v) ≤ (1+rel u)*(1/v) := by
    rw [F, log_exp]
    apply le_trans (mul_le_mul_of_nonneg_left (psi_uniform g hu (exp_le_exp.mpr huv))
      (by positivity))
    field_simp
    exact le_rfl
  have h₁ : 2 * rel u/u = 2 * (u * exp (-u/2) / 25) := by unfold rel; field_simp
  have h₂ : rel u * (1/u) = u * exp (-u/2) / 25 := by unfold rel; field_simp
  apply le_trans (primes_to_psi (by linarith) huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' hu₀.ne']
  linarith only [hi,hb,h₁,h₂,(endpoint g hu).1]

#print axioms t2
#print axioms z3
end SignedReflection.Reciprocal
