import SpectralChen.Reflection.GlobalOrderedGridState

/-! Gluing the finite discrepancy calculation to the GRH estimate. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal

def stop := log 439999

theorem base_bounds : 9.85 ≤ base ∧ base ≤ 9.855 := by
  have h₁ := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^71/18999^5)
  have h₂ := log_le_sub_one_of_pos (by positivity : (0:ℝ)<18999^5/2^71)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h₁ h₂
  unfold base
  push_cast at h₁ h₂
  constructor <;> linarith only [h₁,h₂,log_two_gt_d9,log_two_lt_d9]

theorem initial : State 18999 98550000000 0 := by
  have h : log (↑(18999:ℕ):ℝ) = base := by norm_num [base]
  refine ⟨le_rfl,by decide,?_,?_,?_⟩
  · rw [h]
    exact base_bounds.2.trans (by norm_num [scale])
  · intro u hu hv s hs
    rw [h] at hv
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (exp_lt_exp.mp ((hs p hp).2.1.trans_le (hs p hp).2.2)).not_ge (h.trans_le hu)
    rw [he,sum_empty,h,le_antisymm hu hv]
    norm_num
  intro u v hu huv hv s hs
  rw [h] at hv
  have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
    (exp_lt_exp.mp ((hs p hp).2.1.trans_le (hs p hp).2.2)).not_ge (hv.trans hu)
  rw [he,sum_empty]
  linarith only [log_le_log (base_pos.trans_le hu) huv]

theorem finish : State 439999 129974470013 903952 := data.sound initial

theorem stop_bounds : 12 ≤ stop ∧ stop ≤ 13 := by
  have h : log (↑(439999:ℕ):ℝ) = stop := by norm_num [stop]
  refine ⟨?_,h.symm.trans_le (finish.approx.trans (by norm_num [scale]))⟩
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2^18)
    (by norm_num : (2:ℝ)^18 ≤ 439999)
  rw [log_pow] at h₁
  push_cast at h₁
  unfold stop
  linarith only [h₁,log_two_gt_d9]

theorem decay {u : ℝ} (hu : stop ≤ u) :
    u*exp (-u/2) ≤ 13/660 ∧ exp (-u/2) ≤ 1/660 ∧ 1/exp u ≤ 1/439999 := by
  have he : exp stop = 439999 := exp_log (by norm_num)
  have hs : 660 ≤ exp (stop/2) := by
    rw [← sqrt_exp,he,Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := mul_le_mul hs (add_one_le_exp ((u-stop)/2)) (by linarith) (exp_pos _).le
  rw [← exp_add,show stop/2 + (u-stop)/2 = u/2 by ring] at h
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),
    inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact ⟨by linarith only [h,hu,stop_bounds.2],by linarith only [h,hu],
    one_div_le_one_div_of_le (by norm_num) (he.symm.trans_le (exp_le_exp.mpr hu))⟩

theorem tail (g : GRH) {u v : ℝ} (hu : stop ≤ u) (hv : u ≤ v) :
    Cap u v 0.0018 := by
  intro s hs
  have h := envelope g (show start ≤ u by linarith [start_bounds.2,stop_bounds.1])
    hv s (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1.le,(hs p hp).2.2⟩)
  rw [log_div (by linarith [stop_bounds.1]) (by linarith [stop_bounds.1])] at h
  obtain ⟨a,b,c⟩ := decay hu
  linarith only [h,a,b,c,(decay (hu.trans hv)).1]

theorem cap (g : GRH) {u v : ℝ} (hu : base ≤ u) (hv : u ≤ v) :
    Cap u v 0.002 := by
  intro s hs
  rcases le_total stop u with h|h
  · exact (tail g h hv s hs).trans (by linarith)
  have he : log (↑(439999:ℕ):ℝ) = stop := by norm_num [stop]
  rcases le_total v stop with h'|h'
  · exact (finish.uniform u v hu hv (h'.trans_eq he.symm) s hs).trans (by linarith)
  let a := s.filter (fun p : ℕ => (p:ℝ) ≤ exp stop)
  let b := s.filter (fun p : ℕ => ¬(p:ℝ) ≤ exp stop)
  have h₁ := finish.peak u hu (h.trans_eq he.symm) a (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [he]
    exact ⟨(hs p hp).1,(hs p hp).2.1,hp'⟩)
  rw [he] at h₁
  have h₂ := tail g le_rfl h' b (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,not_le.mp hp',(hs p hp).2.2⟩)
  have hj : (∑ p ∈ a, 1/(p:ℝ)) + (∑ p ∈ b, 1/(p:ℝ)) = ∑ p ∈ s, 1/(p:ℝ) :=
    sum_filter_add_sum_filter_not _ _ _
  unfold scale at h₁
  push_cast at h₁
  linarith only [h₁,h₂,hj]

theorem T15 (g : GRH) {u v : ℝ} (hu : 9.875 ≤ u) (hv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u)+0.002 := by
  rw [log_div (by linarith) (by linarith)]
  exact cap g (by linarith [base_bounds.2]) hv s hs

end SpectralChen.Intervals.Rows.Ordered.Grid
