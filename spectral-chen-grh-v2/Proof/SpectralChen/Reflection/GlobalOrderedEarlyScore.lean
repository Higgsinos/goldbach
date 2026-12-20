import SpectralChen.Reflection.GlobalOrderedArchEuler
import Chen.Estimates.Early.ReciprocalMicroScore
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real Finset SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
set_option maxHeartbeats 2500000

def vbase : ℕ → ℕ
  | 38 => 3125000000
  | 40 => 2812500000
  | 45 => 2578125000
  | 47 => 2416992187
  | 50 => 2282714843
  | _ => 0

lemma v_subset {N : ℕ} {x : ℝ} {m : ℕ} (hx : exp x < m)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p)
    (hc : ∀ p : Fin m, p.val.Prime → 3 ≤ p.val → p.val ∈ s) :
    ∏ p ∈ s, (if 7 < p ∨ ¬p ∣ N then (1 - 1 / ((p : ℝ) - 1)) else 1) ≤ V N (exp x) := by
  rw [← prod_filter,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p h
    obtain ⟨ha,hp,hb,hc'⟩ := mem_filter.mp h
    have hy : (p:ℝ) ≤ exp x :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp ha))).trans (Nat.floor_le (exp_pos _).le)
    exact mem_filter.mpr ⟨hc ⟨p,Nat.cast_lt.mp (hy.trans_lt hx)⟩ hp hb,Or.inr hc'⟩
  · intro p h
    have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  intro p h _
  have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

theorem vbase_lower (N : ℕ) {i : ℕ} (hi : i = 38 ∨ i = 40 ∨ i = 45 ∨ i = 47 ∨ i = 50) :
    (vbase i:ℝ)/10000000000 * (score N:ℝ)/15 ≤ V N (exp ((i:ℝ)/16)) := by
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · have hh : exp ((38:ℕ) / (16:ℝ)) < (11:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<11) 111
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((40:ℕ) / (16:ℝ)) < (13:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<13) 118
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((45:ℕ) / (16:ℝ)) < (17:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<17) 131
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((47:ℕ) / (16:ℝ)) < (19:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<19) 136
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13,17} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num
  · have hh : exp ((50:ℕ) / (16:ℝ)) < (23:ℕ) := by
      rw [← lt_log_iff_exp_lt (by positivity)]
      have h := log_lower (by norm_num : (0:ℝ)<23) 145
      norm_num at h ⊢
      linarith only [h]
    refine le_trans ?_ (v_subset hh {3,5,7,11,13,17,19} (by simp; try decide) (by decide))
    norm_num [prod_insert,score,vbase,Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> norm_num

end SignedReflection.Reciprocal.Micro
