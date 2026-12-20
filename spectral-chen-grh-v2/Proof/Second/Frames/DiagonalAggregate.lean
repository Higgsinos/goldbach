import Second.Frames.HSTrace
import Second.Frames.Gram
import Second.Frames.Inverse

/-! The inverse diagonal is averaged over the true column weights. Its
cost is the double Gram sum, with the coefficient at the least common
radical appearing exactly once. -/
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

theorem colH_pair_weight (d e : Finset ℕ) :
    colH d*colH e*singleWeight d e=labelWeight (d∪e) := by
  have hp : colH (d∪e)*colH (d∩e)=colH d*colH e := prod_union_inter
  have hdis : Disjoint (d∩e) ((d∪e).filter (fun p=>p∉d∩e)) := disjoint_left.mpr (by simp +contextual)
  have hset : (d∩e)∪((d∪e).filter (fun p=>p∉d∩e))=d∪e := by
    ext p; simp only [mem_union,mem_inter,mem_filter]; tauto
  have hprod : colH (d∩e)*singleWeight d e=colH (d∪e) := by
    unfold colH singleWeight
    change (∏ p∈d∩e,localH p)*(∏ p∈(d∪e).filter (fun p=>p∉d∩e),localH p)=∏ p∈d∪e,localH p
    rw [←prod_union hdis,hset]
  rw [←hp,mul_assoc,hprod,labelWeight,sq]

theorem rowPrice_total {K N U : ℕ} (A : Finset ℕ→Finset ℕ→ℝ) :
    (∑ d∈labels K N U,(colH d)^2*rowPrice (labels K N U) A colH d)=
      ∑ d∈labels K N U,∑ e∈labels K N U,colH d*colH e*A d e := by
  apply sum_congr rfl
  intro d hd
  have hpos:=colH_pos hd
  unfold rowPrice
  calc
    _ = colH d*(∑ e∈labels K N U,A d e*colH e) := by field_simp [hpos.ne']
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun e he=>by ring

theorem meanPrice_radical {K N U : ℕ} (F : Finset ℕ→ℝ) :
    meanPrice (labels K N U) colH (rowPrice (labels K N U)
      (fun d e=>singleWeight d e*F (d∪e)) colH)=
      (∑ d∈labels K N U,∑ e∈labels K N U,labelWeight (d∪e)*F (d∪e))/columnMass (labels K N U) colH := by
  unfold meanPrice
  rw [rowPrice_total]
  congr 1
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  rw [←mul_assoc,colH_pair_weight]

theorem labelWeight_disjoint {d e : Finset ℕ} (h : Disjoint d e) :
    labelWeight (d∪e)=labelWeight d*labelWeight e := by
  unfold labelWeight colH
  rw [prod_union h,mul_pow]

theorem labelWeight_split (d e : Finset ℕ) :
    labelWeight (d∪e)=labelWeight (d∩e)*labelWeight (d\e)*labelWeight (e\d) := by
  have hs : (d∩e)∪(d\e)∪(e\d)=d∪e := by
    rw [d_split]
    ext p; simp only [mem_union,mem_sdiff]; tauto
  rw [←hs,labelWeight_disjoint,labelWeight_disjoint]
  · exact disjoint_left.mpr (by simp +contextual)
  · rw [d_split]
    exact disjoint_left.mpr (by simp +contextual)

theorem diagonal_split_bound {K N U : ℕ} (F : ℕ→ℝ) (hf : ∀ n,0≤F n) :
    (∑ d∈labels K N U,∑ e∈labels K N U,labelWeight (d∪e)*F (level (d∪e)))≤
      ∑ g∈labels K N U,∑ j∈(labels K N U).filter (fun j=>level g*level j≤U),
        ∑ k∈(labels K N U).filter (fun k=>level g*level k≤U),
          labelWeight g*labelWeight j*labelWeight k * F (level g*level j*level k) := by
  let J:=labels K N U
  let S:=J×ˢJ
  let T:=J×ˢ(J×ˢJ)
  let f (x : Finset ℕ × Finset ℕ):=labelWeight (x.1∪x.2)*F (level (x.1∪x.2))
  let h (x : Finset ℕ × Finset ℕ × Finset ℕ):=if level x.1*level x.2.1≤U ∧ level x.1*level x.2.2≤U then
    labelWeight x.1*labelWeight x.2.1*labelWeight x.2.2*F (level x.1*level x.2.1*level x.2.2) else 0
  let split (x : Finset ℕ × Finset ℕ):=(x.1∩x.2,x.1\x.2,x.2\x.1)
  have hinj : Set.InjOn split ↑S := by
    intro x hx y hy he
    have h1 : x.1∩x.2=y.1∩y.2 := congrArg Prod.fst he
    have h2 : x.1\x.2=y.1\y.2 := congrArg (fun z=>z.2.1) he
    have h3 : x.2\x.1=y.2\y.1 := congrArg (fun z=>z.2.2) he
    apply Prod.ext
    · rw [←d_split x.1 x.2,h1,h2,d_split]
    · rw [←e_split x.1 x.2,h1,h3,e_split]
  have hsub : S.image split⊆T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    obtain ⟨hd,he⟩:=mem_product.mp hy
    exact mem_product.mpr ⟨labels_of_subset hd inter_subset_left,
      mem_product.mpr ⟨labels_of_subset hd sdiff_subset,labels_of_subset he sdiff_subset⟩⟩
  have hval (x : Finset ℕ × Finset ℕ) (hx : x∈S) : f x≤h (split x) := by
    obtain ⟨hd,he⟩:=mem_product.mp hx
    have hd' : level (x.1∩x.2)*level (x.1\x.2)=level x.1 := by
      rw [←disjoint_level,d_split]; exact disjoint_left.mpr (by simp +contextual)
    have he' : level (x.1∩x.2)*level (x.2\x.1)=level x.2 := by
      rw [←disjoint_level,e_split]; exact disjoint_left.mpr (by simp +contextual)
    dsimp [f,h,split]
    rw [ite_eq_left ⟨hd'.trans_le (label_level_le hd),he'.trans_le (label_level_le he)⟩,
      labelWeight_split,common_split_level]
  have hn (x : Finset ℕ × Finset ℕ × Finset ℕ) : 0≤h x := by
    unfold h
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (labelWeight_nonneg _) (labelWeight_nonneg _)) (labelWeight_nonneg _)) (hf _)
    · rfl
  have hh:=sum_le_sum_of_injOn split hinj hsub hval (fun x _ _=>hn x)
  rw [sum_product] at hh
  refine hh.trans_eq ?_
  rw [sum_product]
  apply sum_congr rfl
  intro g hg
  rw [sum_product,sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [sum_filter]
  by_cases hgj : level g*level j≤U
  · simp only [hgj,ite_true,h,Prod.fst,Prod.snd,true_and,J]
  · simp [hgj,h]

end
end Second.Frames
