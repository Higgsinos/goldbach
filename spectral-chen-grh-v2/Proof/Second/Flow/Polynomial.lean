import Second.Flow.Tensor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixed coordinate derivatives of a multiaffine primitive Fourier expansion. -/
def observable (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι) (a : ι → ℝ)
    (s : State ι) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset ι).powerset, if R ⊆ A then
    C A * ∏ q ∈ A \ R, a q * eig r q (s q) else 0

def line (a w : ι → ℝ) (t : ℝ) (p : ι) : ℝ := a p + t*w p

lemma observable_independent (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι) (a : ι → ℝ)
    {p : ι} (hp : p ∈ R) : Independent p (observable r C R a) := by
  intro s b
  unfold observable
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ p := by
      intro h
      subst q
      exact (Finset.mem_sdiff.mp hq).2 hp
    rw [Function.update_of_ne hne]
  · rfl

lemma erase_sdiff_eq (A R : Finset ι) (p : ι) :
    (A \ R).erase p = A \ insert p R := by
  ext q
  simp [Finset.mem_sdiff]
  tauto

lemma observable_derivative_expanded (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a w : ι → ℝ) (s : State ι) (t : ℝ) :
    HasDerivAt (fun z => observable r C R (line a w z) s)
      (∑ A ∈ (Finset.univ : Finset ι).powerset, ∑ p : ι,
        if R ⊆ A ∧ p ∈ A \ R then
          C A * ((∏ q ∈ (A \ R).erase p, line a w t q * eig r q (s q)) *
            (w p * eig r p (s p))) else 0) t := by
  unfold observable
  apply HasDerivAt.fun_sum
  intro A _
  by_cases hR : R ⊆ A
  · simp only [hR, true_and, ite_true]
    have hprod : HasDerivAt (fun z => ∏ q ∈ A \ R, line a w z q * eig r q (s q))
        (∑ p ∈ A \ R, (∏ q ∈ (A \ R).erase p, line a w t q * eig r q (s q)) *
          (w p * eig r p (s p))) t := by
      apply HasDerivAt.fun_finsetProd
      intro q _
      have hlin := (((hasDerivAt_id t).mul_const (w q)).const_add (a q)).mul_const (eig r q (s q))
      simpa [line] using hlin
    have hC := hprod.const_mul (C A)
    convert hC using 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  · simp only [hR, false_and, ite_false, Finset.sum_const_zero]
    exact hasDerivAt_const _ _

/-- At each current amplitude the derivative uses the full mixed partials. -/
lemma observable_derivative (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a w : ι → ℝ) (s : State ι) (t : ℝ) :
    HasDerivAt (fun z => observable r C R (line a w z) s)
      (∑ p : ι, if p ∈ R then 0 else
        w p * eig r p (s p) * observable r C (insert p R) (line a w t) s) t := by
  convert observable_derivative_expanded r C R a w s t using 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ R
  · simp [hp, Finset.mem_sdiff]
  · simp only [hp, ite_false, observable, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : R ⊆ A ∧ p ∈ A
    · have hsub : insert p R ⊆ A := Finset.insert_subset_iff.mpr ⟨h.2,h.1⟩
      have hmem : p ∈ A \ R := Finset.mem_sdiff.mpr ⟨h.2,hp⟩
      simp only [hsub, h.1, hmem, true_and, ite_true, erase_sdiff_eq]
      ring
    · have hsub : ¬ insert p R ⊆ A := by
        simpa [Finset.insert_subset_iff, and_comm] using h
      have hm : ¬ (R ⊆ A ∧ p ∈ A \ R) := by
        intro h'
        exact h ⟨h'.1,(Finset.mem_sdiff.mp h'.2).1⟩
      simp only [hsub, hm, ite_false, mul_zero]

lemma trace_sum (r : ι → ℝ) {κ : Type*} (J : Finset κ) (F : κ → State ι → ℝ) :
    trace r (fun s => ∑ j ∈ J, F j s) = ∑ j ∈ J, trace r (F j) := by
  unfold trace
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma centered_sum (r : ι → ℝ) {κ : Type*} (J : Finset κ)
    (S : State ι → ℝ) (U : κ → State ι → ℝ) :
    centered r S (fun s => ∑ j ∈ J, U j s) = ∑ j ∈ J, centered r S (U j) := by
  unfold centered
  simp only [Finset.mul_sum]
  exact trace_sum r J _

lemma centered_scale (r : ι → ℝ) (S U : State ι → ℝ) (c : ℝ) :
    centered r S (fun s => c * U s) = c * centered r S U := by
  unfold centered
  rw [← trace_mul_const]
  apply congrArg (trace r)
  funext s
  ring

lemma centered_zero (r : ι → ℝ) (S : State ι → ℝ) : centered r S (fun _ => 0) = 0 := by
  simp [centered, trace]

/-- The exact differentiated centered functional, before any maximization. -/
lemma centered_derivative (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a w : ι → ℝ) (S : State ι → ℝ) (t : ℝ) :
    HasDerivAt (fun z => centered r S (observable r C R (line a w z)))
      (∑ p : ι, if p ∈ R then 0 else w p *
        centered r S (fun s => eig r p (s p) * observable r C (insert p R) (line a w t) s)) t := by
  have h : HasDerivAt (fun z => centered r S (observable r C R (line a w z)))
      (centered r S (fun s => ∑ p : ι, if p ∈ R then 0 else
        w p * eig r p (s p) * observable r C (insert p R) (line a w t) s)) t := by
    unfold centered trace
    apply HasDerivAt.fun_sum
    intro s _
    have h := ((observable_derivative r C R a w s t).const_mul (S s-1)).const_mul
      (∏ p, weight r p (s p))
    exact h
  convert h using 1
  rw [centered_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ R
  · simp [hp, centered_zero]
  · simp only [hp, ite_false, mul_assoc]
    exact (centered_scale r S _ _).symm

end
end Second.Flow


