import Second.Flow.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Second.Flow

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskAmplitude (I : Finset ι) (p : ι) : ℝ := if p ∈ I then 1 else 0

/-- Reindexing by the primitive frequencies remaining after a mixed derivative. -/
lemma observable_expansion (r : ι → ℝ) (C : Finset ι → ℝ) (R : Finset ι)
    (a : ι → ℝ) (s : State ι) :
    observable r C R a s = ∑ B ∈ (Finset.univ : Finset ι).powerset,
      if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*mode r B s else 0 := by
  unfold observable mode
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun A _ => A\R) (fun B _ => R∪B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, Finset.disjoint_left.mpr (fun p hp hmem => (Finset.mem_sdiff.mp hmem).2 hp)⟩
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, Finset.subset_union_left⟩
  · intro A hA
    have hR := (Finset.mem_filter.mp hA).2
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hp => hR hp) And.left, fun hp => by by_cases h : p ∈ R; exact Or.inl h; exact Or.inr ⟨hp,h⟩⟩
  · intro B hB
    have hdis := Finset.disjoint_left.mp (Finset.mem_filter.mp hB).2
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hr => hdis hr h⟩⟩
  · intro A hA
    have hR := (Finset.mem_filter.mp hA).2
    have heq : R∪(A\R) = A := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun hp => hR hp) And.left, fun hp => by by_cases h : p ∈ R; exact Or.inl h; exact Or.inr ⟨hp,h⟩⟩
    rw [heq, Finset.prod_mul_distrib]
    ring

lemma observable_short (r : ι → ℝ) (C : Finset ι → ℝ) (R I : Finset ι)
    (a : ι → ℝ) (ha : InAmplitude (maskAmplitude I) a) (s : State ι) :
    observable r C R a s = ∑ B ∈ I.powerset,
      if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*mode r B s else 0 := by
  rw [observable_expansion]
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ I))
  intro B hB hBI
  by_cases hdis : Disjoint R B
  · have hnot : ¬ B ⊆ I := fun h => hBI (Finset.mem_powerset.mpr h)
    have hex : ∃ q, q ∈ B ∧ q ∉ I := by
      by_contra! hn
      exact hnot hn
    obtain ⟨q,hqB,hqI⟩ := hex
    have hq : a q = 0 := by
      have h := ha q
      simp only [maskAmplitude,hqI,ite_false] at h
      exact le_antisymm h.2 h.1
    have hp : ∏ q ∈ B, a q = 0 := Finset.prod_eq_zero hqB hq
    simp [hdis,hp]
  · simp [hdis]

lemma centered_short (r : ι → ℝ) (C : Finset ι → ℝ) (R I : Finset ι)
    (a : ι → ℝ) (ha : InAmplitude (maskAmplitude I) a) (S : State ι → ℝ) :
    centered r S (observable r C R a) = ∑ B ∈ I.powerset,
      if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*coeff r S B else 0 := by
  have heq : observable r C R a = fun s => ∑ B ∈ I.powerset,
      if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*mode r B s else 0 := by
    funext s
    exact observable_short r C R I a ha s
  rw [heq, centered_sum]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hdis : Disjoint R B
  · simp only [hdis, ite_true]
    exact centered_scale r S _ _
  · simp [hdis,centered_zero]

lemma cost_mono (r : ι → ℝ) (hr : ∀ p, 0 < r p) {A I : Finset ι} (h : A ⊆ I) :
    cost r A ≤ cost r I := by
  unfold cost
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro p _ _
  exact Real.log_nonneg (by linarith [hr p])

lemma sum_cost_powerset (r : ι → ℝ) (I : Finset ι) :
    (∑ B ∈ I.powerset, cost r B) = (2:ℝ)^I.card * cost r I / 2 := by
  induction I using Finset.induction_on with
  | empty => simp [cost]
  | insert p I hp ih =>
    rw [Finset.sum_powerset_insert hp, Finset.card_insert_of_notMem hp, cost_insert r hp, pow_succ]
    have heq : (∑ B ∈ I.powerset, cost r (insert p B)) =
        (2:ℝ)^I.card * Real.log (r p+2) + (∑ B ∈ I.powerset, cost r B) := by
      calc
        _ = ∑ B ∈ I.powerset, (Real.log (r p+2)+cost r B) := by
          apply Finset.sum_congr rfl
          intro B hB
          exact cost_insert r (fun h => hp ((Finset.mem_powerset.mp hB) h))
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    rw [heq, ih]
    ring

lemma sum_prices_powerset (r : ι → ℝ) (H η c x : ℝ) (I : Finset ι) :
    (∑ B ∈ I.powerset, freqPrice r H η c x B) =
      6*Real.exp (-x)*(2:ℝ)^I.card*(c+η*(H/2-x+cost r I/2)) := by
  unfold freqPrice
  rw [← Finset.mul_sum]
  have heq : (∑ B ∈ I.powerset, (c+η*(H/2-x+cost r B))) =
      (2:ℝ)^I.card*(c+η*(H/2-x)) + η*(∑ B ∈ I.powerset, cost r B) := by
    calc
      _ = ∑ B ∈ I.powerset, (c+η*(H/2-x)+η*cost r B) := by
        apply Finset.sum_congr rfl
        intro B _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  rw [heq,sum_cost_powerset]
  ring

/-- Exact full short-block Fourier price, with the log mean over all subsets. -/
theorem short_source (r : ι → ℝ) (H η c D x β σ : ℝ) (C : Finset ι → ℝ)
    (I : Finset ι) (hr : ∀ p, 0 < r p) (hβ : 0 < β) (hσ : |σ| ≤ 1)
    {cstar : ℝ} (hstar : 0 ≤ cstar) (hC : ∀ A, |C A| ≤ cstar) (hgate : cost r I ≤ x) :
    SupportBound r H η c D x β σ C (maskAmplitude I)
      (β*cstar*6*Real.exp (-x)*(2:ℝ)^I.card*(c+η*(H/2-x+cost r I/2))) := by
  intro S hS R a ha
  have hfreq : ∀ B ∈ I.powerset, |coeff r S B| ≤ β*freqPrice r H η c x B := by
    intro B hB
    exact hS.2 B ((cost_mono r hr (Finset.mem_powerset.mp hB)).trans hgate)
  have he : ∀ B ∈ I.powerset, 0 ≤ β*freqPrice r H η c x B := fun B hB => (abs_nonneg _).trans (hfreq B hB)
  have hterm : ∀ B ∈ I.powerset, |if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*coeff r S B else 0|
      ≤ cstar*(β*freqPrice r H η c x B) := by
    intro B hB
    by_cases hdis : Disjoint R B
    · simp only [hdis, ite_true, abs_mul]
      have hp : |∏ q ∈ B, a q| ≤ 1 := by
        rw [Finset.abs_prod]
        apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
        intro q _
        rw [abs_of_nonneg (ha q).1]
        apply (ha q).2.trans
        unfold maskAmplitude
        split <;> norm_num
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hp).trans (hC _))
        (hfreq B hB) (abs_nonneg _) hstar
    · simp only [hdis, ite_false, abs_zero]
      exact mul_nonneg hstar (he B hB)
  rw [centered_short r C R I a ha]
  calc
    _ ≤ |σ*(∑ B ∈ I.powerset, if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*coeff r S B else 0)| := le_abs_self _
    _ ≤ |∑ B ∈ I.powerset, if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*coeff r S B else 0| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hσ
    _ ≤ ∑ B ∈ I.powerset, |if Disjoint R B then (C (R∪B)*∏ q ∈ B, a q)*coeff r S B else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ B ∈ I.powerset, cstar*(β*freqPrice r H η c x B) := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, sum_prices_powerset]; ring

end
end Second.Flow
