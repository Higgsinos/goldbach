import Chen.Estimates.Common.ReciprocalProduct
import Chen.Estimates.Common.ReciprocalSample

/-! A common decreasing list of prime coordinates. -/
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Targets Real Finset SpectralChen.Resolvent SpectralChen.Intervals.Rows

variable {r : ℝ} {p : ℕ}

def P (r : ℝ) : List ℕ :=
  ((range (⌊exp r⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 21 ≤ p)).sort (· ≥ ·)

theorem P_sorted (r : ℝ) : (P r).Pairwise (· > ·) := (sortedGT_sort _).pairwise
theorem P_nodup (r : ℝ) : (P r).Nodup := sort_nodup _ _

theorem mem_P : p ∈ P r ↔ Nat.Prime p ∧ 21 ≤ p ∧ (p:ℝ) ≤ exp r := by
  rw [P,mem_sort,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le]
  tauto

theorem mem_seven : p ∈ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ 20 := by
  by_cases hp : p ≤ 20
  · interval_cases p <;> norm_num [seven,Nat.prime_def_minFac]
  · simp [seven,hp]
    omega

theorem P_seven_sorted (r : ℝ) : (P r ++ seven).Pairwise (· > ·) := by
  refine List.pairwise_append.mpr ⟨P_sorted r,by decide,?_⟩
  intro p hp q hq
  have := (mem_P.mp hp).2.1
  have := (mem_seven.mp hq).2.2
  omega

theorem P_seven_nodup (r : ℝ) : (P r ++ seven).Nodup :=
  (P_seven_sorted r).imp fun h => ne_of_gt h

theorem mem_P_seven (hr : 15 ≤ r) :
    p ∈ P r ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp r := by
  rw [List.mem_append,mem_P,mem_seven]
  have h : (20:ℝ) ≤ exp r := by
    linarith only [exp_large hr,exp_le_exp.mpr (show r/2 ≤ r by linarith)]
  constructor
  · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
    · exact ⟨hp,by omega,h₂⟩
    · exact ⟨hp,h₁,(show (p:ℝ) ≤ 20 by exact_mod_cast h₂).trans h⟩
  · intro hs
    rcases le_or_gt p 20 with h₁ | h₁
    · exact Or.inr ⟨hs.1,hs.2.1,h₁⟩
    · exact Or.inl ⟨hs.1,h₁,hs.2.2⟩

theorem v_eq_W (r : ℝ) : v (P r ++ seven) = W (P r ++ seven).toFinset := by
  simpa [v] using v_product _ [] (P_seven_nodup r)

theorem v_le_V (hr : 15 ≤ r) (N : ℕ) : v (P r ++ seven) ≤ V N (exp r) := by
  rw [v_eq_W,W,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr ((mem_P_seven hr).mpr ⟨h₁,h₂,
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
        (Nat.floor_le (exp_pos _).le)⟩)
  · intro p hp
    have h := ((mem_P_seven hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_nonneg.mpr (g_pos h).2.le
  · intro p hp _
    have h := ((mem_P_seven hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_le_self _ (g_pos h).1.le

theorem v_lower (g : GRH) (hr : 15 ≤ r) : 0.738 / r ≤ v (P r ++ seven) := by
  rw [v_eq_W,div_le_iff₀ (by linarith : 0 < r),mul_comm]
  exact Product.lower g hr _ (fun _ hp => (mem_P_seven hr).mp (List.mem_toFinset.mp hp))

theorem P_base (g : GRH) (hr : 200 ≤ r) : 3 * (935/4096) < key r (P r) :=
  key_base g hr (P_nodup _) fun _ hp => mem_P.mp hp

theorem P_scale (g : GRH) (hr : 200 ≤ r)
    (A : List ℕ) (p : ℕ) (I : List ℕ) (he : P r = A ++ p :: I) :
    log p ≤ key r (P r) / v (I ++ seven) ∧ log p ≤ r :=
  key_scale g hr (P_sorted _) (fun _ hp => mem_P.mp hp) A p I he

#print axioms P_scale
#print axioms v_le_V
#print axioms v_lower
end SignedReflection.Reciprocal.Clock
