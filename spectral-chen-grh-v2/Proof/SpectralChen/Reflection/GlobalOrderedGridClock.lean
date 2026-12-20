import SpectralChen.Reflection.GlobalOrderedGridProduct
import Chen.Estimates.Common.ReciprocalPrimes

noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open SignedReflection.Targets Real Finset SpectralChen.Resolvent SpectralChen.Intervals.Rows
open SignedReflection.Reciprocal SignedReflection.Reciprocal.Clock
variable {r : ℝ} {p : ℕ}

theorem mem_P_base (hr : 4.875 ≤ r) :
    p ∈ P r ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp r := by
  rw [List.mem_append,mem_P,mem_seven]
  have h : (20:ℝ) ≤ exp r := by
    have hu := exp_le_exp.mpr (show (4:ℝ) ≤ r by linarith)
    have h₁ := pow_le_pow_left₀ (by norm_num) (show 2.7 ≤ exp 1 by linarith only [exp_one_gt_d9]) 4
    rw [←exp_nat_mul] at h₁
    norm_num at h₁
    linarith
  constructor
  · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
    · exact ⟨hp,by omega,h₂⟩
    · exact ⟨hp,h₁,(show (p:ℝ) ≤ 20 by exact_mod_cast h₂).trans h⟩
  · intro hs
    rcases le_or_gt p 20 with h₁ | h₁
    · exact Or.inr ⟨hs.1,hs.2.1,h₁⟩
    · exact Or.inl ⟨hs.1,h₁,hs.2.2⟩

theorem v_le_V_base (hr : 4.875 ≤ r) (N : ℕ) : v (P r ++ seven) ≤ V N (exp r) := by
  rw [v_eq_W,W,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr ((mem_P_base hr).mpr ⟨h₁,h₂,
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
        (Nat.floor_le (exp_pos _).le)⟩)
  · intro p hp
    have h := ((mem_P_base hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_nonneg.mpr (g_pos h).2.le
  · intro p hp _
    have h := ((mem_P_base hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_le_self _ (g_pos h).1.le

theorem mem_P_seven (hr : 9.875 ≤ r) :
    p ∈ P r ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp r :=
  mem_P_base (by linarith)

theorem v_le_V (hr : 9.875 ≤ r) (N : ℕ) : v (P r ++ seven) ≤ V N (exp r) :=
  v_le_V_base (by linarith) N

theorem v_lower (g : GRH) (hr : 9.875 ≤ r) : 0.738 / r ≤ v (P r ++ seven) := by
  rw [v_eq_W,div_le_iff₀ (by linarith : 0 < r),mul_comm]
  exact W_lower g hr _ (fun _ hp => (mem_P_seven hr).mp (List.mem_toFinset.mp hp))

end SpectralChen.Intervals.Rows.Ordered.Grid
