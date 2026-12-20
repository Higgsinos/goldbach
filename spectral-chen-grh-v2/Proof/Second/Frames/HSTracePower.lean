import Second.Frames.HSTrace

/-! Power moments of the positive column trace, with the common radical
extracted before dropping relative coprimality. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
def innerMassPow (power K N U : ℕ) (g : Finset ℕ) : ℝ :=
  ∑ j ∈ (labels K N U).filter (fun j => level g*level j ≤ U),
    (((level g*level j:ℕ):ℝ)/U)^power * labelWeight j

theorem innerMassPow_nonneg (power K N U : ℕ) (g : Finset ℕ) :
    0 ≤ innerMassPow power K N U g :=
  sum_nonneg fun j _ => by unfold labelWeight; positivity

theorem HS_trace_pow (power : ℕ) {K N U : ℕ} (hU : 0 < U) :
    (∑ d ∈ labels K N U, ∑ e ∈ labels K N U,
      ((level (d∪e):ℝ)/(U:ℝ)^2)^power*(singleWeight d e)^2) ≤
    ∑ g ∈ labels K N U, (innerMassPow power K N U g)^2 / ((level g:ℝ)^power) := by
  let J := labels K N U
  let S := J ×ˢ J
  let T := J ×ˢ (J ×ˢ J)
  let f (x : Finset ℕ × Finset ℕ) := ((level (x.1∪x.2):ℝ)/(U:ℝ)^2)^power*(singleWeight x.1 x.2)^2
  let F (x : Finset ℕ × Finset ℕ × Finset ℕ) :=
    if level x.1*level x.2.1 ≤ U ∧ level x.1*level x.2.2 ≤ U then
      ((((level x.1*level x.2.1:ℕ):ℝ)/U)^power * labelWeight x.2.1)*
      ((((level x.1*level x.2.2:ℕ):ℝ)/U)^power * labelWeight x.2.2)/((level x.1:ℝ)^power) else 0
  let split (x : Finset ℕ × Finset ℕ) := (x.1∩x.2,x.1\x.2,x.2\x.1)
  have hinj : Set.InjOn split ↑S := by
    intro x hx y hy he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun x => x.2.1) he
    have h3 := congrArg (fun x => x.2.2) he
    change x.1∩x.2 = y.1∩y.2 at h1
    change x.1\x.2 = y.1\y.2 at h2
    change x.2\x.1 = y.2\y.1 at h3
    apply Prod.ext
    · rw [← d_split x.1 x.2, h1, h2, d_split]
    · rw [← e_split x.1 x.2, h1, h3, e_split]
  have hsub : S.image split ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hd,he⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨labels_of_subset hd inter_subset_left,
      mem_product.mpr ⟨labels_of_subset hd sdiff_subset,labels_of_subset he sdiff_subset⟩⟩
  have hval (x : Finset ℕ × Finset ℕ) (hx : x ∈ S) : f x ≤ F (split x) := by
    obtain ⟨hd,he⟩ := mem_product.mp hx
    have hg : 0 < level (x.1∩x.2) := label_level_pos (labels_of_subset hd inter_subset_left)
    have hU' : (0:ℝ) < U := by exact_mod_cast hU
    have hg' : (0:ℝ) < level (x.1 ∩ x.2) := by exact_mod_cast hg
    have hd' : level (x.1∩x.2)*level (x.1\x.2) = level x.1 := by
      rw [← disjoint_level, d_split]
      exact disjoint_left.mpr (by simp +contextual)
    have he' : level (x.1∩x.2)*level (x.2\x.1) = level x.2 := by
      rw [← disjoint_level, e_split]
      exact disjoint_left.mpr (by simp +contextual)
    dsimp [f,F,split]
    rw [ite_eq_left ⟨hd'.trans_le (label_level_le hd), he'.trans_le (label_level_le he)⟩,
      common_split_level, singleWeight_sq]
    push_cast
    apply le_of_eq
    simp only [div_pow, mul_pow]
    field_simp [hg'.ne', hU'.ne']
    rw [← pow_mul, ← pow_mul, Nat.mul_comm power 2]
    ring
  have hnn (x : Finset ℕ × Finset ℕ × Finset ℕ) (hx : x ∈ T) : 0 ≤ F x := by
    unfold F
    split_ifs
    · unfold labelWeight
      positivity
    · rfl
  have h := sum_le_sum_of_injOn split hinj hsub hval (fun x hx _ => hnn x hx)
  rw [sum_product] at h
  refine h.trans_eq ?_
  rw [sum_product]
  apply sum_congr rfl
  intro g hg
  rw [sum_product]
  unfold innerMassPow
  rw [sum_filter, sq, sum_mul, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  dsimp only [F, Prod.fst, Prod.snd]
  by_cases hgj : level g*level j ≤ U <;> by_cases hgk : level g*level k ≤ U <;>
    simp [hgj,hgk]

end
end Second.Frames




