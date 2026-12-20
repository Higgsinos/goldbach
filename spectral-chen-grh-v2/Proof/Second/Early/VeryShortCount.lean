import Second.Early.VeryShortMarks

/-! The omitted higher-power bases and the square endpoints use the
same exact count of actual small prime bases. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity
open scoped Classical
open SpectralChen.Resolvent.Finite.Early (basis listed_prime)

set_option maxRecDepth 32768

theorem baseCount02_bound {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N)
    (hu : log N<((row.left+1:ℕ):ℝ)/16) : baseCount N ≤ row.baseCount := by
  let F := (Icc 1 N.sqrt).filter Nat.Prime
  let S := F.filter fun p => p ≤ 1500
  let T := F.filter fun p => ¬p ≤ 1500
  let B := (basis.filter (fun p => p ≤ row.endRoot)).toFinset
  have hN' := upper02_sqrt hr hN hu
  have hS : S ⊆ ({2,3,5,7}:Finset ℕ)∪B := by
    intro p hp
    obtain ⟨hp,h1500⟩ := mem_filter.mp hp
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hmem).2.trans hN'
    by_cases h : 11 ≤ p
    · apply mem_union_right
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨listed_prime hpr h h1500,decide_eq_true hu⟩)
    · apply mem_union_left
      have hh := hpr.two_le
      interval_cases p <;> norm_num at hpr <;> decide
  have hSc := (card_le_card hS).trans (card_union_le _ _)
  have hB : B.card ≤ (basis.filter (fun p => p ≤ row.endRoot)).length := List.toFinset_card_le _
  have hS' : S.card ≤ 4+(basis.filter (fun p => p ≤ row.endRoot)).length := by
    have he : ({2,3,5,7}:Finset ℕ).card=4 := by decide
    rw [he] at hSc
    omega
  have hT : T⊆Icc 1501 row.endRoot := by
    intro p hp
    obtain ⟨hp,h1500⟩ := mem_filter.mp hp
    obtain ⟨hmem,_⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp hmem).2.trans hN'⟩
  have hT' := card_le_card hT
  rw [Nat.card_Icc] at hT'
  have hsplit : S.card+T.card=F.card := card_filter_add_card_filter_not (s:=F) (fun p => p ≤ 1500)
  have hh : rows02.all (fun row => decide (row.baseCount=(basis.filter (fun p => p ≤ row.endRoot)).length+4+(row.endRoot-1500)))=true := by decide +kernel
  have hrow := of_decide_eq_true ((List.all_eq_true.mp hh) row hr)
  change F.card ≤ row.baseCount
  omega

theorem very_short_shared_endpoint {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) :
    let c := actualCell02 N row hr hN hu
    (3*(baseCount N:ℝ)+55)*(log N/4)/c.Bstar ≤ 3*(3*(row.baseCount:ℝ)+55)*(row.left+1)/(10*(row.root:ℝ)^2) := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  have hroot := root02_height hr hl
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hR : (0:ℝ)<row.root := by exact_mod_cast hroot.1
  have hRs : (row.root:ℝ)^2 ≤ N := by
    have hl' := mul_le_mul_of_nonneg_left hroot.2 (by norm_num : (0:ℝ) ≤ 2)
    have he := exp_le_exp.mpr hl'
    rw [show 2*log (row.root:ℝ)=log (row.root:ℝ)+log (row.root:ℝ) by ring,exp_add,exp_log hR,show 2*(log N/2)=log N by ring,exp_log hN'] at he
    simpa [pow_two] using he
  have hv : (5/16:ℝ) ≤ activeSurvival N Z02 := by rw [←vacant02]; exact active_ge_vacant N Z02
  have hB : (5/96:ℝ)*(row.root:ℝ)^2 ≤ c.Bstar := by
    have h := mul_le_mul hRs hv (by norm_num : (0:ℝ) ≤ 5/16) hN'.le
    change (5/96)*(row.root:ℝ)^2 ≤ (N:ℝ)/6*activeSurvival N Z02
    nlinarith only [h]
  have hcount : (baseCount N:ℝ) ≤ row.baseCount := by exact_mod_cast baseCount02_bound hr hN hu
  have hL : log N/4 ≤ ((row.left+1:ℕ):ℝ)/64 := by linarith
  have hC := mul_le_mul (show 3*(baseCount N:ℝ)+55 ≤ 3*(row.baseCount:ℝ)+55 by linarith) hL (by positivity) (by positivity)
  refine (div_le_div₀ (by positivity) hC (by positivity) hB).trans_eq ?_
  push_cast
  field_simp [hR.ne'] <;> ring

end Second.Early


