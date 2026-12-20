import Second.Frames.HSTrace

/-! Elementary positive multiple estimates for the inner column trace.
Only the size and squarefree prime support of a column are used. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def coefficientWeight (d : Finset ℕ) : ℝ := ∏ p ∈ d, (2:ℝ)/((p:ℝ)-2)

def eulerWeight (d : Finset ℕ) : ℝ := ∏ p ∈ d, (2:ℝ)/((p:ℝ)*((p:ℝ)-2))

theorem labelWeight_prod {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    labelWeight d = ∏ p ∈ d, 1/((p:ℝ)-2) := by
  unfold labelWeight colH
  rw [← prod_pow]
  exact prod_congr rfl (fun p hp => localH_sq (prime_mem_label hd hp).2.1)

theorem coefficient_nonneg {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    0 ≤ coefficientWeight d := by
  unfold coefficientWeight
  apply prod_nonneg
  intro p hp
  have hh : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  exact div_nonneg (by norm_num) (by linarith)

theorem eulerWeight_nonneg {P d : Finset ℕ}
    (hd : d ⊆ P) (hP : ∀ p ∈ P, 3 ≤ p) : 0 ≤ eulerWeight d := by
  unfold eulerWeight
  apply prod_nonneg
  intro p hp
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hP p (hd hp)
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))

theorem level_weight_expand {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    (level d : ℝ)*labelWeight d = ∑ r ∈ d.powerset, coefficientWeight r := by
  rw [labelWeight_prod hd]
  unfold level
  rw [Nat.cast_prod, ← prod_mul_distrib]
  have he (p : ℕ) (hp : p ∈ d) : (p:ℝ)*(1/((p:ℝ)-2)) = 2/((p:ℝ)-2)+1 := by
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
    field_simp [show (p:ℝ)-2 ≠ 0 by linarith]
    ring
  rw [prod_congr rfl he, Finset.prod_add]
  simp [coefficientWeight]

theorem coefficient_div_level {K N U : ℕ} {d : Finset ℕ} (hd : d ∈ labels K N U) :
    coefficientWeight d / level d = eulerWeight d := by
  unfold coefficientWeight level eulerWeight
  rw [Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [div_div, mul_comm ((p:ℝ)-2)]
  
theorem multiples_column_count {K N U : ℕ} {g r : Finset ℕ}
    (hg : g ∈ labels K N U) (hr : r ∈ labels K N U) :
    ((labels K N U).filter (fun j => level g*level j ≤ U ∧ r ⊆ j)).card ≤
      U/(level g*level r) := by
  let S := (labels K N U).filter (fun j => level g*level j ≤ U ∧ r ⊆ j)
  let F (j : Finset ℕ) := level (j\r)
  have hmap : ∀ j ∈ S, F j ∈ Icc 1 (U/(level g*level r)) := by
    intro j hj
    obtain ⟨hj',hcap,hsub⟩ := mem_filter.mp hj
    have hle : level r * level (j\r) = level j := by
      rw [← disjoint_level, union_sdiff_of_subset hsub]
      exact disjoint_left.mpr (by simp +contextual)
    have hpos := label_level_pos (labels_of_subset hj' (sdiff_subset : j\r ⊆ j))
    refine mem_Icc.mpr ⟨hpos,?_⟩
    apply Nat.le_div_iff_mul_le (Nat.mul_pos (label_level_pos hg) (label_level_pos hr)) |>.mpr
    unfold F
    rw [show level (j\r)*(level g*level r) = level g*(level r*level (j\r)) by ring, hle]
    exact hcap
  have hinj : Set.InjOn F ↑S := by
    intro j hj j' hj' he
    obtain ⟨hj₁,_,hj₂⟩ := mem_filter.mp hj
    obtain ⟨hj₁',_,hj₂'⟩ := mem_filter.mp hj'
    have hp : (level (j\r)).primeFactors = j\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁ (sdiff_subset hp)).1)
    have hp' : (level (j'\r)).primeFactors = j'\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁' (sdiff_subset hp)).1)
    change level (j\r) = level (j'\r) at he
    have hsd : j\r = j'\r := hp.symm.trans ((congrArg Nat.primeFactors he).trans hp')
    rw [← union_sdiff_of_subset hj₂, hsd, union_sdiff_of_subset hj₂']
  exact (card_le_card_of_injOn F hmap hinj).trans (by simp)

theorem innerMass_euler {K N U : ℕ} {g : Finset ℕ} (hg : g ∈ labels K N U)
    (hU : 0 < U) :
    innerMass K N U g ≤ ∑ r ∈ labels K N U, eulerWeight r := by
  let J := labels K N U
  let T := J.filter (fun j => level g*level j ≤ U)
  have hU' : (0:ℝ) < U := by exact_mod_cast hU
  have hg' : (0:ℝ) < level g := by exact_mod_cast label_level_pos hg
  have hsum (j : Finset ℕ) (hj : j ∈ T) :
      ((level g*level j:ℕ):ℝ)/U * labelWeight j =
        (level g : ℝ)/U * ∑ r ∈ J, if r ⊆ j then coefficientWeight r else 0 := by
    have hj' : j ∈ J := (mem_filter.mp hj).1
    have hpow : j.powerset = J.filter (fun r => r ⊆ j) := by
      ext r
      simp only [mem_powerset, mem_filter]
      exact ⟨fun hr => ⟨labels_of_subset hj' hr,hr⟩,And.right⟩
    rw [← sum_filter, ← hpow, ← level_weight_expand hj']
    push_cast
    ring
  unfold innerMass
  change (∑ j ∈ T, _) ≤ _
  rw [sum_congr rfl hsum, ← mul_sum, sum_comm]
  have hboth (r : Finset ℕ) :
      (∑ j ∈ T, if r ⊆ j then coefficientWeight r else 0) =
        (((J.filter (fun j => level g*level j ≤ U ∧ r ⊆ j)).card:ℝ))*coefficientWeight r := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : T.filter (fun j => r ⊆ j) = J.filter (fun j => level g*level j ≤ U ∧ r ⊆ j) := by
      ext j
      simp [T,and_assoc]
    rw [he]
  rw [sum_congr rfl (fun r _ => hboth r), mul_sum]
  apply sum_le_sum
  intro r hr
  have hpos : (0:ℝ) < level r := by exact_mod_cast label_level_pos hr
  have hc : (((J.filter (fun j => level g*level j ≤ U ∧ r ⊆ j)).card:ℕ):ℝ) ≤
      (U:ℝ)/((level g:ℝ)*level r) := by
    have hn := multiples_column_count hg hr
    rw [le_div_iff₀ (mul_pos hg' hpos)]
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.mul_pos (label_level_pos hg) (label_level_pos hr))).mp hn
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (coefficient_nonneg hr))
    (by positivity)).trans_eq ?_
  rw [← coefficient_div_level hr]
  field_simp [hg'.ne', hU'.ne', hpos.ne']

theorem euler_sum_product (K N U : ℕ) :
    (∑ r ∈ labels K N U, eulerWeight r) ≤
      ∏ p ∈ eligible K N U, (1+2/((p:ℝ)*((p:ℝ)-2))) := by
  let P := eligible K N U
  unfold labels
  have h := sum_le_sum_of_subset_of_nonneg (filter_subset (fun d : Finset ℕ => (∏ p ∈ d,p) ≤ U) P.powerset)
    (f := eulerWeight) (fun r hr _ => eulerWeight_nonneg (mem_powerset.mp hr)
      (fun p hp => (mem_filter.mp hp).2.2.1))
  refine h.trans_eq ?_
  rw [show (∏ p ∈ P, (1+2/((p:ℝ)*((p:ℝ)-2)))) =
    ∑ r ∈ P.powerset, eulerWeight r by
      simp only [add_comm (1:ℝ), prod_add,eulerWeight,prod_const_one,mul_one]]

end
end Second.Frames

