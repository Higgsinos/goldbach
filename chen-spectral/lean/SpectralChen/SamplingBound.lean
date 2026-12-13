import SpectralChen.SamplingLimit

/-!
# A majorant uniform over all compact paths

The total mass of a mark is at most the unrestricted prime budget. If the
sample contributes, every remaining product has logarithmic length at
least δ. This bounds every internal ratio by 2/δ.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma budget_nonneg (N d : ℕ) : 0 ≤ budget N d :=
  Finset.sum_nonneg fun p hp => ((positive_bias N d).weight p hp).le

lemma budget_bound : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → budget N d ≤ 2*log N := by
  filter_upwards [initial.budget_limit.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop 1] with N ht hn
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  intro d hd
  refine le_trans (show budget N d ≤ budget N 1 from ?_) ((div_lt_iff₀ hl).mp ht).le
  have hs : options N d ⊆ options N 1 := by
    intro p hp
    have hv := option_size hd hp
    obtain ⟨hpr,hpc,_⟩ := option_mem.mp hp
    have h₁ := (Nat.coprime_mul_iff_right.mp hpc).1
    refine option_mem.mpr ⟨hpr,by simpa only [mul_one] using h₁,?_⟩
    simpa [height] using (Nat.cast_le (α:=ℝ)).mpr ((Nat.le_mul_of_pos_left p hd).trans hv)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    ((positive_bias N 1).weight p hp).le)

theorem path_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ r : Stream, Good n N d r → (∀ x ∈ marks n N d r, δ ≤ x) →
        |score n N d r| ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := last_weight_bound δ hδ
    refine ⟨max B 0,le_max_right _ _,?_⟩
    filter_upwards [hB,eventually_gt_atTop 1] with N hh hN
    intro d hd hd' r hg hp
    let q := finalPrime N d (r 0)
    have hq : q ∈ lastPrimes N d := hg
    have hv := (positive_last N d).index _ hq
    have hx : (q:ℝ) ≤ height N d := by
      rw [height,le_div_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
      have h := (Finset.mem_filter.mp hq).2.2.2.2
      exact_mod_cast (show d*q ≤ N by omega)
    have ht : δ ≤ width N d := by
      have hu : δ ≤ Wave.len N q := hp _ (by simp [marks,draws,q])
      exact hu.trans (div_le_div_of_nonneg_right (log_le_log (by positivity) hx)
        (log_natCast_nonneg _))
    have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have hf : 0 ≤ lastWeight N d := by unfold lastWeight; positivity
    rw [score,ite_eq_right hv.ne',abs_of_nonneg hf]
    exact (hh d hd hd' ht).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨(2/δ)*B,by positivity,?_⟩
    filter_upwards [hb,budget_bound,eventually_gt_atTop 1] with N hh hv hN
    intro d hd _ r hg hp
    let p := nextPrime N d (r 0)
    obtain ⟨ht,hu⟩ := (show p ∈ options N d ∧ Good n N (d*p) (rest r) from hg)
    obtain ⟨h₁,h₂⟩ := (show δ ≤ Wave.len N p ∧
        ∀ x ∈ marks n N (d*p) (rest r), δ ≤ x from List.forall_mem_cons.mp hp)
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have h₃ := (positive_bias N d).index p ht
    have h₄ := hh (d*p) (Nat.mul_pos hd h₃) (option_size hd ht) (rest r) hu h₂
    let m := (draws (n+1) N d r).prod
    have hm : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg.factor.1).1).1
    have hpm : p ∣ m := by
      unfold m
      rw [draws,List.prod_cons]
      exact dvd_mul_right p _
    have hlog : δ*log N ≤ log m :=
      ((le_div_iff₀ hl).mp h₁).trans (log_le_log (by exact_mod_cast h₃)
        (Nat.cast_le.mpr (Nat.le_of_dvd hm hpm)))
    have hc : budget N d / log m ≤ 2/δ :=
      (div_le_div₀ (by positivity) (hv d hd) (mul_pos hδ hl) hlog).trans_eq
        (by field_simp)
    rw [score,abs_div,abs_mul,abs_of_nonneg (budget_nonneg N d),
      abs_of_nonneg (log_natCast_nonneg _),mul_div_right_comm]
    exact mul_le_mul hc h₄ (abs_nonneg _) (by positivity)

theorem observations_bounded {F : Form} (hf : Stable F) (j n : ℕ) (hj : n ≤ j) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ r, ‖observation F j n N r‖ ≤ B := by
  obtain ⟨C,hC⟩ := hf.bound (n+1)
  have hc : 0 ≤ C := zero_le_one.trans hC.pos
  obtain ⟨D,hD,hb⟩ := path_bound (show (0:ℝ) < 1/(j+2:ℝ) by positivity) n
  refine ⟨D*C,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with N he hN
  intro r
  rw [observation,readout,Real.norm_eq_abs]
  by_cases hs : score n N 1 r = 0
  · rw [hs,zero_mul,abs_zero]
    positivity
  have hg := good_of_score hs
  rw [hg.sample_eq hf hj]
  split
  · next h =>
    rw [abs_mul]
    exact mul_le_mul (he 1 Nat.one_pos hN r hg h)
      (hC.size _ (by
        have hh := (Finset.mem_filter.mp hg.factor.1).2.2.1
        rw [marks,List.length_map,← hg.factor.2.length_eq,hh]) (marks_nonneg _ _ _ _))
      (abs_nonneg _) hD
  · rw [mul_zero,abs_zero]
    positivity

end SpectralChen.Sampling
