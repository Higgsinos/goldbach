import Second.Flow.Source

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier coefficients in the unnormalized primitive basis. -/
def spectralCoeff (r : ι → ℝ) (F : State ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ p ∈ A, r p)*trace r (fun s => F s*mode r A s)

lemma local_kernel (r : ι → ℝ) (p : ι) (hr : 0 < r p) (a b : Bool) :
    weight r p a * (1+r p*eig r p a*eig r p b) = if a = b then 1 else 0 := by
  have h0 : r p ≠ 0 := hr.ne'
  have h1 : 1+r p ≠ 0 := by positivity
  cases a <;> cases b <;> simp [weight,eig,h0,h1] <;> field_simp [h0,h1] <;> ring

/-- Full tensor inversion, with the actual unit-group weights. -/
lemma spectral_inversion (r : ι → ℝ) (hr : ∀ p, 0 < r p) (F : State ι → ℝ) (s : State ι) :
    observable r (spectralCoeff r F) ∅ (fun _ => 1) s = F s := by
  simp only [observable, Finset.empty_subset, ite_true, Finset.sdiff_empty, one_mul, spectralCoeff, trace, mode]
  calc
    _ = ∑ A ∈ (Finset.univ : Finset ι).powerset, ∑ t : State ι,
        ((∏ p, weight r p (t p))*F t) * ∏ p ∈ A, (r p*eig r p (t p)*eig r p (s p)) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    _ = ∑ t : State ι, ((∏ p, weight r p (t p))*F t) * ∏ p, (1+r p*eig r p (t p)*eig r p (s p)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum, ← Finset.prod_one_add]
    _ = ∑ t : State ι, (∏ p, if t p = s p then (1:ℝ) else 0)*F t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_right_comm, ← Finset.prod_mul_distrib]
      apply congrArg (fun x => x*F t)
      exact Finset.prod_congr rfl (fun p _ => local_kernel r p (hr p) (t p) (s p))
    _ = F s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        have hne : ∃ p, t p ≠ s p := by
          by_contra! hn
          exact ht (funext hn)
        obtain ⟨p,hp⟩ := hne
        have hzero : ∏ p, (if t p = s p then (1:ℝ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
        rw [hzero,zero_mul]
      · simp

/-- Difference of the two vertex values gives the mixed derivative. -/
lemma observable_vertex_difference (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (p : ι) (hp : p ∉ R) (s : State ι) :
    observable r C R (fun _ => 1) (Function.update s p false) -
      observable r C R (fun _ => 1) (Function.update s p true) =
      (1+(r p)⁻¹)*observable r C (insert p R) (fun _ => 1) s := by
  simp only [observable, one_mul]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : R ⊆ A
  · by_cases hAp : p ∈ A
    · have he : p ∈ A\R := Finset.mem_sdiff.mpr ⟨hAp,hp⟩
      have hs : insert p R ⊆ A := Finset.insert_subset_iff.mpr ⟨hAp,hA⟩
      simp only [hA, hs, ite_true]
      have hprod : ∀ b : Bool, (∏ q ∈ (A\R).erase p, eig r q ((Function.update s p b) q)) =
          ∏ q ∈ (A\R).erase p, eig r q (s q) := by
        intro b
        apply Finset.prod_congr rfl
        intro q hq
        rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase (A\R) (fun q => eig r q ((Function.update s p true) q)) he]
      rw [Function.update_self, Function.update_self, hprod false, hprod true, erase_sdiff_eq]
      simp [eig]
      ring
    · have hs : ¬ insert p R ⊆ A := by simp [Finset.insert_subset_iff,hAp]
      simp only [hA,hs,ite_true,ite_false,mul_zero,sub_eq_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ p := by intro h; subst q; exact hAp (Finset.mem_sdiff.mp hq).1
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · have hs : ¬ insert p R ⊆ A := by simp [Finset.insert_subset_iff,hA]
    simp [hA,hs]

/-- Occupied coordinates that are not differentiated. -/
def occupation (R : Finset ι) (s : State ι) : ℕ :=
  ∑ q ∈ (Finset.univ : Finset ι)\R, if s q then 1 else 0

def vacant (r : ι → ℝ) (R : Finset ι) : ℝ :=
  ∏ q ∈ (Finset.univ : Finset ι)\R, weight r q false

def forwardDiff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => f k
  | n+1, k => forwardDiff f n k - forwardDiff f n (k+1)

lemma vacant_pos (r : ι → ℝ) (hr : ∀ p, 0 < r p) (R : Finset ι) : 0 < vacant r R :=
  Finset.prod_pos (fun p _ => local_weight_pos r p (hr p) false)

lemma vacant_insert (r : ι → ℝ) (R : Finset ι) {p : ι} (hp : p ∉ R) :
    vacant r R = weight r p false * vacant r (insert p R) := by
  unfold vacant
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩),erase_sdiff_eq]

lemma occupation_update (R : Finset ι) {p : ι} (hp : p ∉ R) (s : State ι) (b : Bool) :
    occupation R (Function.update s p b) = occupation (insert p R) s + if b then 1 else 0 := by
  unfold occupation
  rw [← Finset.sum_erase_add _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩), Function.update_self]
  congr 1
  rw [← erase_sdiff_eq]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]

/-- Exact vertex identity for every mixed derivative and in every dimension. -/
theorem analytic_vertex (r : ι → ℝ) (hr : ∀ p, 0 < r p) (f : ℕ → ℝ)
    (R : Finset ι) (s : State ι) :
    observable r (spectralCoeff r (fun t => f (occupation ∅ t)/vacant r ∅)) R (fun _ => 1) s =
      forwardDiff f R.card (occupation R s)/vacant r R := by
  induction R using Finset.induction_on generalizing s with
  | empty => rw [spectral_inversion r hr]; simp [forwardDiff]
  | insert p R hp ih =>
    let C := spectralCoeff r (fun t => f (occupation ∅ t)/vacant r ∅)
    have heq := observable_vertex_difference r C R p hp s
    rw [show observable r C R (fun _ => 1) (Function.update s p false) = _ from ih _,
      show observable r C R (fun _ => 1) (Function.update s p true) = _ from ih _] at heq
    rw [occupation_update R hp, occupation_update R hp] at heq
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, ite_true] at heq
    rw [← sub_div, vacant_insert r R hp] at heq
    have hw : 0 < weight r p false := local_weight_pos r p (hr p) false
    have hinv : weight r p false * (1+(r p)⁻¹) = 1 := by
      simp only [weight, Bool.false_eq_true, ite_false]
      have h0 : r p ≠ 0 := (hr p).ne'
      have h1 : 1+r p ≠ 0 := ne_of_gt (by linarith [hr p])
      field_simp [h0,h1]
      <;> ring
    change observable r C (insert p R) (fun _ => 1) s = _
    rw [Finset.card_insert_of_notMem hp, forwardDiff]
    have hpos : 0 < 1+(r p)⁻¹ := by have := hr p; positivity
    apply (mul_right_inj' (ne_of_gt hpos)).mp
    rw [← heq]
    have hv := vacant_pos r hr (insert p R)
    have hi : (weight r p false)⁻¹ = 1+(r p)⁻¹ := by
      rw [inv_eq_one_div, div_eq_iff hw.ne', mul_comm]
      exact hinv.symm
    rw [div_eq_mul_inv, mul_inv_rev, hi, div_eq_mul_inv]
    ring

end
end Second.Flow
