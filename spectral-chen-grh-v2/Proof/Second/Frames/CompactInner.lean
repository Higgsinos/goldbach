import Second.Frames.CompactCount
import Second.Frames.CompactProducts

/-! First and second normalized moments of the true column trace. The
fixed-radical decomposition retains the count in the complete odd unit
classes, including the square-root size error. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def rootCoefficient (r : Finset ℕ) : ℝ := coefficientWeight r/√(level r)

theorem rootCoefficient_nonneg {K N U : ℕ} {r : Finset ℕ} (hr : r∈labels K N U) :
    0≤rootCoefficient r := div_nonneg (coefficient_nonneg hr) (sqrt_nonneg _)

theorem rootCoefficient_prod {K N U : ℕ} {r : Finset ℕ} (hr : r∈labels K N U) :
    rootCoefficient r = ∏ p∈r,2/(√(p:ℝ)*((p:ℝ)-2)) := by
  unfold rootCoefficient coefficientWeight level
  rw [Nat.cast_prod,Real.sqrt_prod r (fun p _=>by positivity),←prod_div_distrib]
  exact prod_congr rfl fun p hp=>by rw [div_div,mul_comm ((p:ℝ)-2)]

theorem rootCoefficient_total {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤U) :
    (∑ r∈labels K N U,rootCoefficient r)≤2 := by
  let P:=eligible K N U
  have hP : ∀ p∈P,p.Prime ∧ 7≤p ∧ p≤U := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,eligible_ge_seven h3 h5 hp,by simpa using (mem_filter.mp hp).1⟩
  let F (r : Finset ℕ):=∏ p∈r,2/(√(p:ℝ)*((p:ℝ)-2))
  have hsum : (∑ r∈labels K N U,F r)≤∑ r∈P.powerset,F r := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro r hr hnot
    unfold F
    apply prod_nonneg
    intro p hp
    exact compact_root_nonneg (hP p ((mem_powerset.mp hr) hp)).2.1
  have hmain : (∑ r∈labels K N U,rootCoefficient r)=∑ r∈labels K N U,F r :=
    sum_congr rfl fun r hr=>rootCoefficient_prod hr
  rw [hmain]
  refine hsum.trans ?_
  rw [←show (∏ p∈P,(1+2/(√(p:ℝ)*((p:ℝ)-2))))=∑ r∈P.powerset,F r by
    simp only [F,add_comm (1:ℝ),prod_add,prod_const_one,mul_one]]
  exact compact_root_product hU hP

theorem eulerWeight_total_compact {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤U) :
    (∑ r∈labels K N U,eulerWeight r)≤1.14 := by
  refine (euler_sum_product K N U).trans (compact_euler_product hU ?_)
  intro p hp
  exact ⟨(mem_filter.mp hp).2.1,eligible_ge_seven h3 h5 hp,by simpa using (mem_filter.mp hp).1⟩

theorem compact_multiples_empty {K N U : ℕ} {g r : Finset ℕ} (hg : g∈labels K N U)
    (hcap : U<level g*level r) : columnMultiples K N U g r=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj',hh,hs⟩:=mem_filter.mp hj
  have hlev : level r≤level j := Nat.le_of_dvd (label_level_pos hj') (prod_dvd_prod_of_subset _ _ (fun p=>p) hs)
  exact (not_le_of_gt hcap) ((Nat.mul_le_mul_left _ hlev).trans hh)

theorem compact_coefficient_scale {K N U : ℕ} {g r : Finset ℕ}
    (hg : g∈labels K N U) (hr : r∈labels K N U) (hcap : level g*level r≤U) :
    (level g:ℝ)/U*coefficientWeight r≤√((level g:ℝ)/U)*rootCoefficient r := by
  have hg' : (0:ℝ)<level g := by exact_mod_cast label_level_pos hg
  have hr' : (0:ℝ)<level r := by exact_mod_cast label_level_pos hr
  have hU' : (0:ℝ)<U := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (label_level_pos hg) (label_level_pos hr)) hcap)
  have hcap' : (level g:ℝ)*level r≤U := by exact_mod_cast hcap
  let x:=(level g:ℝ)/U
  have hx : 0<x := by unfold x; positivity
  have hxr : x*(level r:ℝ)≤1 := by unfold x; rw [div_mul_eq_mul_div,div_le_one hU']; exact hcap'
  have hy : √x*√(level r:ℝ)≤1 := by
    rw [←sqrt_mul hx.le]
    exact (sqrt_le_iff).mpr ⟨by norm_num,by simpa using hxr⟩
  have hsc : x≤√x/√(level r:ℝ) := by
    rw [le_div_iff₀ (sqrt_pos.2 hr')]
    have h := mul_le_mul_of_nonneg_left hy (sqrt_nonneg x)
    rw [mul_one,←mul_assoc,mul_self_sqrt hx.le] at h
    exact h
  have hnon:=coefficient_nonneg hr
  unfold rootCoefficient
  exact (mul_le_mul_of_nonneg_right hsc hnon).trans_eq (by ring)

theorem innerMassPow_compact_one {K N U : ℕ} {g : Finset ℕ}
    (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤U) (hg : g∈labels K N U) :
    innerMassPow 1 K N U g≤(4/15)*1.14+2*√((level g:ℝ)/U) := by
  let J:=labels K N U
  let T:=J.filter (fun j=>level g*level j≤U)
  let x:=(level g:ℝ)/U
  have hU' : (0:ℝ)<U := by exact_mod_cast (show 0<U by omega)
  have hg' : (0:ℝ)<level g := by exact_mod_cast label_level_pos hg
  have hx : 0<x := by unfold x; positivity
  have hsum (j : Finset ℕ) (hj : j∈T) :
      (((level g*level j:ℕ):ℝ)/U)^1*labelWeight j=
      x*(∑ r∈J,if r⊆j then coefficientWeight r else 0) := by
    have hj':= (mem_filter.mp hj).1
    have hpow : j.powerset=J.filter (fun r=>r⊆j) := by
      ext r; simp only [mem_powerset,mem_filter]
      exact ⟨fun hr=>⟨labels_of_subset hj' hr,hr⟩,And.right⟩
    rw [←sum_filter,←hpow,←level_weight_expand hj']
    unfold x
    push_cast
    ring
  unfold innerMassPow
  change (∑ j∈T,_)≤_
  rw [sum_congr rfl hsum,←mul_sum,sum_comm,mul_sum]
  have hentry (r : Finset ℕ) (hr : r∈J) :
      x*(∑ j∈T,if r⊆j then coefficientWeight r else 0)≤
        (4/15)*eulerWeight r+√x*rootCoefficient r := by
    have he : T.filter (fun j=>r⊆j)=columnMultiples K N U g r := by
      ext j; simp [T,J,columnMultiples,and_assoc]
    rw [←sum_filter,he,sum_const,nsmul_eq_mul]
    by_cases hc : level g*level r≤U
    · have hh := (column_multiples30 h3 h5 hg hr).1
      have hr' : (0:ℝ)<level r := by exact_mod_cast label_level_pos hr
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (coefficient_nonneg hr)) hx.le
      have h2 := compact_coefficient_scale hg hr hc
      have hE : x*((4/15)*((U:ℝ)/(level g*level r))*coefficientWeight r)=(4/15)*eulerWeight r := by
        rw [←coefficient_div_level hr]
        unfold x
        field_simp [hg'.ne',hr'.ne',hU'.ne']
      change (level g:ℝ)/U*coefficientWeight r≤_ at h2
      unfold x at h1 hE
      unfold x
      nlinarith only [h1,h2,hE]
    · rw [compact_multiples_empty hg (lt_of_not_ge hc),card_empty,Nat.cast_zero,zero_mul,mul_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (eulerWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) (fun p hp=>(mem_filter.mp hp).2.2.1)))
        (mul_nonneg (sqrt_nonneg _) (rootCoefficient_nonneg hr))
  refine (sum_le_sum hentry).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have he:=eulerWeight_total_compact (N:=N) h3 h5 hU
  have hr:=rootCoefficient_total (N:=N) h3 h5 hU
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (by simpa [x,J,mul_comm] using mul_le_mul_of_nonneg_left hr (sqrt_nonneg x))

theorem innerMassPow_compact_two {K N U : ℕ} {g : Finset ℕ}
    (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤U) (hg : g∈labels K N U) :
    innerMassPow 2 K N U g≤(2/15)*1.14+4.8*√((level g:ℝ)/U) := by
  let J:=labels K N U
  let T:=J.filter (fun j=>level g*level j≤U)
  let x:=(level g:ℝ)/U
  have hU' : (0:ℝ)<U := by exact_mod_cast (show 0<U by omega)
  have hg' : (0:ℝ)<level g := by exact_mod_cast label_level_pos hg
  have hx : 0<x := by unfold x; positivity
  have hsum (j : Finset ℕ) (hj : j∈T) :
      (((level g*level j:ℕ):ℝ)/U)^2*labelWeight j=
      x^2*(∑ r∈J,if r⊆j then (level j:ℝ)*coefficientWeight r else 0) := by
    have hj':= (mem_filter.mp hj).1
    have hpow : j.powerset=J.filter (fun r=>r⊆j) := by
      ext r; simp only [mem_powerset,mem_filter]
      exact ⟨fun hr=>⟨labels_of_subset hj' hr,hr⟩,And.right⟩
    rw [←sum_filter,←hpow,←mul_sum,←level_weight_expand hj']
    unfold x
    push_cast
    ring
  unfold innerMassPow
  change (∑ j∈T,_)≤_
  rw [sum_congr rfl hsum,←mul_sum,sum_comm,mul_sum]
  have hentry (r : Finset ℕ) (hr : r∈J) :
      x^2*(∑ j∈T,if r⊆j then (level j:ℝ)*coefficientWeight r else 0)≤
        (2/15)*eulerWeight r+(12/5)*√x*rootCoefficient r := by
    have he : T.filter (fun j=>r⊆j)=columnMultiples K N U g r := by
      ext j; simp [T,J,columnMultiples,and_assoc]
    rw [←sum_filter,he,←sum_mul]
    by_cases hc : level g*level r≤U
    · have hh := (column_multiples30 h3 h5 hg hr).2
      have hr' : (0:ℝ)<level r := by exact_mod_cast label_level_pos hr
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (coefficient_nonneg hr)) (sq_nonneg x)
      have h2 := mul_le_mul_of_nonneg_left (compact_coefficient_scale hg hr hc) (by norm_num : (0:ℝ)≤12/5)
      have hE : x^2*((level r:ℝ)*((2/15)*((U:ℝ)/(level g*level r))^2+(12/5)*((U:ℝ)/(level g*level r)))*coefficientWeight r)=
          (2/15)*eulerWeight r+(12/5)*x*coefficientWeight r := by
        rw [←coefficient_div_level hr]
        unfold x
        field_simp [hg'.ne',hr'.ne',hU'.ne'] <;> ring
      rw [hE] at h1
      change x^2*((∑ j∈columnMultiples K N U g r,(level j:ℝ))*coefficientWeight r)≤_
      exact h1.trans (by unfold x at ⊢; nlinarith only [h2])
    · rw [compact_multiples_empty hg (lt_of_not_ge hc),sum_empty,zero_mul,mul_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (eulerWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) (fun p hp=>(mem_filter.mp hp).2.2.1)))
        (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (rootCoefficient_nonneg hr))
  refine (sum_le_sum hentry).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have he:=eulerWeight_total_compact (N:=N) h3 h5 hU
  have hr:=rootCoefficient_total (N:=N) h3 h5 hU
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    ((mul_le_mul_of_nonneg_left hr (by positivity : 0≤(12/5)*√x)).trans_eq (by ring))

end
end Second.Frames


