import SpectralChen.Reflection.GlobalOrderedMicroCubes
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Finset Real
open Lower (cube)
set_option maxHeartbeats 1500000

theorem average {u : ℝ} (hu : 7 ≤ u) (M m : ℕ) :
    (∑ p ∈ Powers.bases M, ∑ k ∈ range m, cube u p k) ≤ 0.546 := by
  let s := (Powers.bases M).filter (· ≤ 1024)
  let t := (Powers.bases M).filter (fun p => ¬p ≤ 1024)
  have h₁ : (∑ p ∈ s, ∑ k ∈ range m, cube u p k) ≤ 0.481 := by
    refine (sum_le_sum (fun p hp => small_cube
      (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2 hu)).trans ?_
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 10^9),← Nat.cast_sum]
    have hs : s ⊆ Ioc 0 1024 := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos,h⟩
    have hx := check_fees.2
    rw [← Nat.sub_zero 1024,Shell.total_eq _ (by decide)] at hx
    exact (Nat.cast_le.mpr ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans
      hx)).trans (by norm_num)
  have h₂ : (∑ p ∈ t, ∑ k ∈ range m, cube u p k) ≤ 0.065 := by
    let f := fun p : ℕ => 2.08/√(↑(p-1:ℕ):ℝ)
    have hs : t ⊆ Ico 1025 (M+1025) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      have hh := (mem_Icc.mp (mem_filter.mp hp).1).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have he (p : ℕ) (hp : p ∈ Ico 1025 (M+1025)) (_ : p ∉ t) :
        0 ≤ f p - f (p+1) := by
      have := (mem_Ico.mp hp).1
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num)
        (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (sqrt_le_sqrt (Nat.cast_le.mpr (by omega))))
    have h' (p : ℕ) (hp : p ∈ t) : (∑ k ∈ range m, cube u p k) ≤ f p - f (p+1) :=
      big_cube (mem_filter.mp (mem_filter.mp hp).1).2 (not_le.mp (mem_filter.mp hp).2) u
    refine ((sum_le_sum h').trans (sum_le_sum_of_subset_of_nonneg hs he)).trans ?_
    have hh := sum_Ico_sub f (by omega : 1025 ≤ M+1025)
    rw [sum_sub_distrib] at hh ⊢
    rw [← neg_sub,hh,neg_sub]
    apply (sub_le_self _ (show 0 ≤ f (M+1025) by unfold f;positivity)).trans
    norm_num [f]
  rw [← sum_filter_add_sum_filter_not (Powers.bases M) (fun p => p ≤ 1024)]
  exact (add_le_add h₁ h₂).trans (by norm_num)

end SpectralChen.Intervals.Rows.Ordered.Micro
