import Second.Frames.CRT

/-! Positive Hilbert–Schmidt trace comparison on the complete squarefree
column set. Common factors are extracted before the coprimality relaxation. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

def labelWeight (d : Finset ℕ) : ℝ := (colH d)^2

theorem labelWeight_nonneg (d : Finset ℕ) : 0 ≤ labelWeight d := sq_nonneg _

theorem labels_of_subset {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ⊆ d) : e ∈ labels K N U := by
  unfold labels at *
  obtain ⟨h1,h2⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨mem_powerset.mpr (he.trans (mem_powerset.mp h1)),?_⟩
  have hpos : 0 < ∏ p ∈ d, p := level_pos (s := d)
    (fun p hp => (mem_filter.mp ((mem_powerset.mp h1) hp)).2.1)
  exact (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) he)).trans h2

theorem label_level_pos {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    0 < level d := level_pos fun p hp => (prime_mem_label hd hp).1

theorem label_level_le {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    level d ≤ U := (mem_filter.mp hd).2

theorem disjoint_level {d e : Finset ℕ} (he : Disjoint d e) :
    level (d∪e) = level d * level e := by
  unfold level
  exact prod_union he

theorem d_split (d e : Finset ℕ) : d∩e ∪ d \ e = d := by
  ext p
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

theorem e_split (d e : Finset ℕ) : d∩e ∪ e \ d = e := by
  ext p
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

theorem common_split_level (d e : Finset ℕ) :
    level (d ∪ e) = level (d ∩ e)*level (d \ e)*level (e \ d) := by
  have hs : (d ∩ e) ∪ (d \ e) ∪ (e \ d) = d ∪ e := by
    rw [d_split]
    ext p
    simp only [mem_union, mem_sdiff]
    tauto
  rw [← hs, disjoint_level, disjoint_level]
  · exact disjoint_left.mpr (by simp +contextual)
  · rw [d_split]
    exact disjoint_left.mpr (by simp +contextual)

theorem singleWeight_sq (d e : Finset ℕ) :
    (singleWeight d e)^2 = labelWeight (d\e)*labelWeight (e\d) := by
  unfold singleWeight labelWeight colH
  have hs : (d ∪ e).filter (fun p => p ∉ d ∩ e) = (d\e) ∪ (e\d) := by
    ext p
    simp only [mem_filter, mem_inter, mem_union, mem_sdiff]
    tauto
  rw [hs, prod_union, mul_pow]
  exact disjoint_left.mpr (by simp +contextual)

def innerMass (K N U : ℕ) (g : Finset ℕ) : ℝ :=
  ∑ j ∈ (labels K N U).filter (fun j => level g*level j ≤ U),
    ((level g*level j:ℕ):ℝ)/U * labelWeight j

theorem innerMass_nonneg (K N U : ℕ) (g : Finset ℕ) :
    0 ≤ innerMass K N U g :=
  sum_nonneg fun j _ => by unfold labelWeight; positivity

theorem HS_trace {K N U : ℕ} (hU : 0 < U) :
    (∑ d ∈ labels K N U, ∑ e ∈ labels K N U,
      ((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2) ≤
    ∑ g ∈ labels K N U, (innerMass K N U g)^2 / level g := by
  let J := labels K N U
  let S := J ×ˢ J
  let T := J ×ˢ (J ×ˢ J)
  let f (x : Finset ℕ × Finset ℕ) := ((level (x.1∪x.2):ℝ)/(U:ℝ)^2)*(singleWeight x.1 x.2)^2
  let F (x : Finset ℕ × Finset ℕ × Finset ℕ) :=
    if level x.1*level x.2.1 ≤ U ∧ level x.1*level x.2.2 ≤ U then
      (((level x.1*level x.2.1:ℕ):ℝ)/U * labelWeight x.2.1)*
      (((level x.1*level x.2.2:ℕ):ℝ)/U * labelWeight x.2.2)/(level x.1:ℝ) else 0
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
    field_simp [hg'.ne', hU'.ne']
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
  unfold innerMass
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


