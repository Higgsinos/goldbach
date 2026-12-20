import Second.Frames.DiagonalAggregate
import Second.Frames.CompactHarmonicNorm

/-! The totient of the actual common radical is assigned to its three
coprime pieces before enlarging the positive diagonal sum. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def phiWeight (d : Finset ℕ) : ℝ := labelWeight d*(level d).totient

theorem phiWeight_nonneg (d : Finset ℕ) : 0≤ phiWeight d := mul_nonneg (labelWeight_nonneg d) (Nat.cast_nonneg _)

theorem phiWeight_disjoint {d e : Finset ℕ} (h : Disjoint d e)
    (hd : ∀ p∈d,p.Prime) (he : ∀ p∈e,p.Prime) : phiWeight (d∪e)=phiWeight d*phiWeight e := by
  unfold phiWeight
  rw [labelWeight_disjoint h,card_level (fun p hp=>(mem_union.mp hp).elim (hd p) (he p)),
    prod_union h,Nat.cast_mul,←card_level hd,←card_level he]
  ring

theorem phiWeight_split {d e : Finset ℕ} (hd : ∀ p∈d,p.Prime) (he : ∀ p∈e,p.Prime) :
    phiWeight (d∪e)=phiWeight (d∩e)*phiWeight (d\e)*phiWeight (e\d) := by
  have hs : (d∩e)∪(d\e)∪(e\d)=d∪e := by
    rw [d_split]
    ext p; simp only [mem_union,mem_sdiff]; tauto
  rw [←hs,phiWeight_disjoint,phiWeight_disjoint]
  · exact disjoint_left.mpr (by simp +contextual)
  · intro p hp; exact hd p (mem_inter.mp hp).1
  · intro p hp; exact hd p (mem_sdiff.mp hp).1
  · rw [d_split]; exact disjoint_left.mpr (by simp +contextual)
  · rw [d_split]; exact hd
  · intro p hp; exact he p (mem_sdiff.mp hp).1

theorem phiWeight_split_bound {K N U : ℕ} (F : ℕ→ℝ) (hf : ∀ n,0≤ F n) :
    (∑ d∈labels K N U,∑ e∈labels K N U,phiWeight (d∪e)*F (level (d∪e)))≤
      ∑ g∈labels K N U,∑ j∈(labels K N U).filter (fun j=>level g*level j≤ U),
        ∑ k∈(labels K N U).filter (fun k=>level g*level k≤ U),
          phiWeight g*phiWeight j*phiWeight k * F (level g*level j*level k) := by
  let J:=labels K N U
  let S:=J×ˢJ
  let T:=J×ˢ(J×ˢJ)
  let f (x : Finset ℕ × Finset ℕ):=phiWeight (x.1∪x.2)*F (level (x.1∪x.2))
  let h (x : Finset ℕ × Finset ℕ × Finset ℕ):=if level x.1*level x.2.1≤ U ∧ level x.1*level x.2.2≤ U then
    phiWeight x.1*phiWeight x.2.1*phiWeight x.2.2*F (level x.1*level x.2.1*level x.2.2) else 0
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
  have hval (x : Finset ℕ × Finset ℕ) (hx : x∈S) : f x≤ h (split x) := by
    obtain ⟨hd,he⟩:=mem_product.mp hx
    have hd' : level (x.1∩x.2)*level (x.1\x.2)=level x.1 := by
      rw [←disjoint_level,d_split]; exact disjoint_left.mpr (by simp +contextual)
    have he' : level (x.1∩x.2)*level (x.2\x.1)=level x.2 := by
      rw [←disjoint_level,e_split]; exact disjoint_left.mpr (by simp +contextual)
    dsimp [f,h,split]
    rw [ite_eq_left ⟨hd'.trans_le (label_level_le hd),he'.trans_le (label_level_le he)⟩,
      phiWeight_split (fun p hp=>(prime_mem_label hd hp).1) (fun p hp=>(prime_mem_label he hp).1),common_split_level]
  have hn (x : Finset ℕ × Finset ℕ × Finset ℕ) : 0≤ h x := by
    unfold h
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (phiWeight_nonneg _) (phiWeight_nonneg _)) (phiWeight_nonneg _)) (hf _)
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
  by_cases hgj : level g*level j≤ U
  · simp only [hgj,ite_true,h,Prod.fst,Prod.snd,true_and,J]
  · simp [hgj,h]

end
end Second.Frames

