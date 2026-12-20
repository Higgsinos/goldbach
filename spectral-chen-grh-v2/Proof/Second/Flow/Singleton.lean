import Second.Flow.Bounds

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma observable_update_inactive (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a : ι → ℝ) (p : ι) (b : ℝ) (hp : p ∈ R) (s : State ι) :
    observable r C R (Function.update a p b) s = observable r C R a s := by
  unfold observable
  apply Finset.sum_congr rfl
  intro A _
  split_ifs
  · congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ p := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    rw [Function.update_of_ne hne]
  · rfl

/-- A single primitive amplitude changes the full observable by its exact mixed partial. -/
lemma observable_update_active (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a : ι → ℝ) (p : ι) (δ : ℝ) (hp : p ∉ R) (s : State ι) :
    observable r C R (Function.update a p (a p+δ)) s = observable r C R a s +
      δ*eig r p (s p)*observable r C (insert p R) a s := by
  unfold observable
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : R ⊆ A
  · by_cases hAp : p ∈ A
    · have he : p ∈ A \ R := Finset.mem_sdiff.mpr ⟨hAp,hp⟩
      have hs : insert p R ⊆ A := Finset.insert_subset_iff.mpr ⟨hAp,hA⟩
      simp only [hA, hs, ite_true]
      have hprod : ∏ q ∈ (A \ R).erase p, Function.update a p (a p+δ) q * eig r q (s q) =
          ∏ q ∈ (A \ R).erase p, a q * eig r q (s q) := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase (A \ R) (fun q => a q * eig r q (s q)) he]
      rw [Function.update_self, hprod, erase_sdiff_eq]
      ring
    · have hs : ¬ insert p R ⊆ A := by simp [Finset.insert_subset_iff, hAp]
      simp only [hA, hs, ite_true, ite_false, mul_zero, add_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ p := by intro h; subst q; exact hAp (Finset.mem_sdiff.mp hq).1
      rw [Function.update_of_ne hne]
  · have hs : ¬ insert p R ⊆ A := by simp [Finset.insert_subset_iff, hA]
    simp [hA, hs]

lemma centered_add (r : ι → ℝ) (S U V : State ι → ℝ) :
    centered r S (fun s => U s+V s) = centered r S U + centered r S V := by
  unfold centered trace
  simp only [mul_add, Finset.sum_add_distrib]

/-- The exact linear price for increasing only one amplitude. In this case both
channel prices belong to the original amplitude box. -/
theorem support_singleton (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ)
    (a : ι → ℝ) (p : ι) {u d δ A B A' B' α : ℝ}
    (hr : 0 < r p) (hu : 0 < u) (hu' : u < 1) (hη : 0 ≤ η) (hβ : 0 < β)
    (ha : ∀ q, 0 ≤ a q) (hδ : 0 ≤ δ) (hd : Real.log (r p+2) ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hα : δ*((r p)⁻¹/u) ≤ α)
    (h0 : SupportBound r H η c D x β σ C a (A+β*B))
    (hopp : SupportBound r H η c D (x-d) (β*attenuation r p u d) (-σ) C a
      (A'+β*attenuation r p u d*B')) :
    SupportBound r H η c D x β σ C (Function.update a p (a p+δ))
      (A+α*(A+A') + β*(B+α*(B+attenuation r p u d*B'))) := by
  intro S hS R lam hlam
  let v := Function.update lam p (min (lam p) (a p))
  let e := lam p-v p
  have hv : InAmplitude a v := by
    intro q
    by_cases h : q = p
    · subst q
      simp only [v, Function.update_self]
      exact ⟨le_min (hlam p).1 (ha p), min_le_right _ _⟩
    · have hq := hlam q
      simpa [v, Function.update_of_ne h, h] using hq
  have he : 0 ≤ e ∧ e ≤ δ := by
    have h := (hlam p).2
    rw [Function.update_self] at h
    change 0 ≤ lam p - Function.update lam p (min (lam p) (a p)) p ∧ _
    simp only [e, v, Function.update_self]
    by_cases h' : lam p ≤ a p
    · simp [min_eq_left h', hδ]
    · rw [min_eq_right (le_of_not_ge h')]
      constructor <;> linarith
  have heq : Function.update v p (v p+e) = lam := by
    have hpe : v p+e = lam p := by unfold e; ring
    rw [hpe]
    simp [v, Function.update_idem]
  have hbase := h0 S hS R v hv
  have hatt := (attenuation_pos r p hr hu.le (d := d)).le
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hsum : 0 ≤ A+β*B+A'+β*attenuation r p u d*B' := by positivity
  by_cases hp : p ∈ R
  · have hObs : observable r C R lam = observable r C R v := by
      funext s
      rw [← heq, observable_update_inactive r C R v p _ hp]
    rw [hObs]
    calc
      _ ≤ A+β*B := hbase
      _ ≤ A+β*B + α*(A+β*B+A'+β*attenuation r p u d*B') := by
        linarith [mul_nonneg hα0 hsum]
      _ = _ := by ring
  · let U := observable r C (insert p R) v
    have hU : Independent p U := observable_independent r C _ _ (Finset.mem_insert_self p R)
    have hR := feasible_R r H η c D x β p hr S hS hβ
    have hL := feasible_L r H η c D x β p hr S hS hβ hη hu.le hu' hd
    have hcR : σ * centered r (channel r p 0 S) U ≤ A+β*B := h0 _ hR _ _ hv
    have hcL : (-σ) * centered r (channel r p u S) U ≤ A'+β*attenuation r p u d*B' :=
      hopp _ hL _ _ hv
    have hObs : observable r C R lam = fun s => observable r C R v s +
        e*(eig r p (s p)*U s) := by
      funext s
      rw [← heq, observable_update_active r C R v p e hp]
      change observable r C R v s + e*eig r p (s p)*U s = _
      ring
    rw [hObs, centered_add, centered_scale, channel_difference r p hr hu S U hU]
    calc
      _ = σ * centered r S (observable r C R v) +
          e*((r p)⁻¹/u)*(σ*centered r (channel r p 0 S) U + (-σ)*centered r (channel r p u S) U) := by ring
      _ ≤ A+β*B + e*((r p)⁻¹/u)*(A+β*B+A'+β*attenuation r p u d*B') := by
        apply add_le_add hbase
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg he.1 (by positivity))
        linarith
      _ ≤ A+β*B + α*(A+β*B+A'+β*attenuation r p u d*B') := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_right _ hsum
        exact (mul_le_mul_of_nonneg_right he.2 (by positivity)).trans hα
      _ = _ := by ring

end
end Second.Flow
