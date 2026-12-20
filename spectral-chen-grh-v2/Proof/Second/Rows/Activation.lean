import Second.Rows.ActualCap
import Second.Rows.CommonTransfer
import Second.Flow.ParameterBounds

/-! Exact activation of the virtual unoccupied coordinates. The tail
outside that event retains the sign of the two physical responses. -/
noncomputable section
namespace Second.Rows.ActualDensity
open Finset Real
open scoped Classical
open Second.Flow

def virtualSurvival (N : ℕ) (Z : ℝ) : ℝ :=
  ∏ p : I Z, if active N Z p then 1 else Second.Flow.weight (r Z) p false

def virtualZero (N : ℕ) (Z : ℝ) (s : State (I Z)) : Prop :=
  ∀ p : I Z, ¬ active N Z p → s p = false

def localMask (N : ℕ) (Z : ℝ) (p : I Z) (b : Bool) : ℝ :=
  if active N Z p then 1 else if b = false then 1 else 0

def virtualMask (N : ℕ) (Z : ℝ) (s : State (I Z)) : ℝ :=
  ∏ p : I Z, localMask N Z p (s p)

theorem virtualSurvival_pos (N : ℕ) (Z : ℝ) : 0 < virtualSurvival N Z :=
  prod_pos fun p _ => by
    split
    · norm_num
    · exact local_weight_pos _ _ (r_pos Z p) false

theorem survival_factor (N : ℕ) (Z : ℝ) :
    vacant (r Z) ∅ = activeSurvival N Z*virtualSurvival N Z := by
  unfold vacant activeSurvival virtualSurvival
  rw [sdiff_empty,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : active N Z p <;> simp [h]

theorem virtualMask_eq (N : ℕ) (Z : ℝ) (s : State (I Z)) :
    virtualMask N Z s = if virtualZero N Z s then 1 else 0 := by
  by_cases h : virtualZero N Z s
  · rw [ite_eq_left h]
    unfold virtualMask
    apply prod_eq_one
    intro p hp
    by_cases ha : active N Z p
    · simp [localMask,ha]
    · simp [localMask,ha,h p ha]
  · rw [ite_eq_right h]
    unfold virtualZero at h
    push Not at h
    obtain ⟨p,ha,hs⟩ := h
    exact prod_eq_zero (mem_univ p) (by simp [localMask,ha,hs])

theorem virtualMask_bounds (N : ℕ) (Z : ℝ) (s : State (I Z)) :
    0 ≤ virtualMask N Z s ∧ virtualMask N Z s ≤ 1 := by
  rw [virtualMask_eq]
  split <;> norm_num

theorem occupation_zero_match (N : ℕ) (Z : ℝ) (s : State (I Z))
    (h : virtualZero N Z s) : occupation ∅ s = activeCount N Z s := by
  unfold occupation activeCount
  simp only [sdiff_empty,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases ha : active N Z p
  · cases hs : s p <;> simp [ha,hs]
  · rw [h p ha]
    simp [ha]

theorem occupation_pos_of_not_virtualZero (N : ℕ) (Z : ℝ) (s : State (I Z))
    (h : ¬virtualZero N Z s) : occupation ∅ s ≠ 0 := by
  unfold virtualZero at h
  push Not at h
  obtain ⟨p,ha,hs⟩ := h
  have hs' : s p = true := by cases h : s p <;> simp_all
  unfold occupation
  simp only [sdiff_empty]
  have hh := single_le_sum (f:=fun q : I Z => if s q then (1:ℕ) else 0)
    (fun q _ => Nat.zero_le _) (mem_univ p)
  simp only [hs',ite_true] at hh
  omega

theorem trace_row_virtualMask (N : ℕ) (Z : ℝ) (hit : State (I Z)) :
    trace (r Z) (fun s => Density.row (r Z) (active N Z) hit s * virtualMask N Z s) =
      virtualSurvival N Z := by
  have he : (fun s => Density.row (r Z) (active N Z) hit s * virtualMask N Z s) =
      fun s => ∏ p, Density.localDensity (r Z) (active N Z) hit p (s p)*localMask N Z p (s p) := by
    funext s
    unfold Density.row virtualMask
    rw [prod_mul_distrib]
  rw [he,trace_factorized (r Z) (fun p b => Density.localDensity (r Z) (active N Z) hit p b*localMask N Z p b)]
  unfold virtualSurvival
  apply prod_congr rfl
  intro p hp
  by_cases ha : active N Z p
  · have h : ∀ b, localMask N Z p b = 1 := by intro b; simp [localMask,ha]
    simpa only [h,mul_one,ha,ite_true] using Density.local_trace (r Z) (r_pos Z) (active N Z) hit p
  · simp [localMask,Density.localDensity,ha]

theorem trace_row_masked_observable (N : ℕ) (Z : ℝ) (hit : State (I Z))
    (u : ℕ → ℝ) :
    trace (r Z) (fun s => Density.row (r Z) (active N Z) hit s*virtualMask N Z s*
        u (occupation ∅ s)) = virtualSurvival N Z*u (activeCount N Z hit) := by
  have he : (fun s => Density.row (r Z) (active N Z) hit s*virtualMask N Z s*u (occupation ∅ s)) =
      fun s => u (activeCount N Z hit) * (Density.row (r Z) (active N Z) hit s*virtualMask N Z s) := by
    funext s
    by_cases hV : virtualZero N Z s
    · rw [occupation_zero_match N Z s hV]
      by_cases h : ∀ p, active N Z p → s p = hit p
      · rw [activeCount_dep N Z hit s h]
        ring
      · push Not at h
        obtain ⟨p,ha,hn⟩ := h
        have hz : Density.row (r Z) (active N Z) hit s = 0 := by
          unfold Density.row
          exact prod_eq_zero (mem_univ p) (by simp [Density.localDensity,ha,hn])
        simp [hz]
    · simp [virtualMask_eq N Z s,hV]
  rw [he,trace_mul_const,trace_row_virtualMask,mul_comm]

theorem lowF_nonpos_posDegree {h : ℝ} {k : ℕ} (hh : 64 ≤ h) (hk : k ≠ 0) :
    lowF (h*k) ≤ 0 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : 64 ≤ h*k := hh.trans (by simpa using mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ h))
  exact (low_large hs).1.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

/-- At positive virtual occupation the F response is negative, so the
full tensor gives a lower estimate for the physical F moment. -/
theorem virtual_F_row (N : ℕ) (Z : ℝ) (hit : State (I Z)) {h : ℝ} (hh : 64 ≤ h) :
    trace (r Z) (fun s => Density.row (r Z) (active N Z) hit s * lowF (h*occupation ∅ s)) ≤
      virtualSurvival N Z*lowF (h*activeCount N Z hit) := by
  have h := trace_row_masked_observable N Z hit (fun k => lowF (h*k))
  rw [← h]
  apply trace_mono _ (r_pos Z)
  intro s
  by_cases hs : virtualZero N Z s
  · simp [virtualMask_eq N Z s,hs]
  · have hF := lowF_nonpos_posDegree hh (occupation_pos_of_not_virtualZero N Z s hs)
    simp only [virtualMask_eq,ite_eq_right hs,mul_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Density.row_nonneg _ (r_pos Z) _ hit s) hF

/-- The negative virtual tail in the V response costs at most e_h in
each row, with the sign paid before summing actual prime powers. -/
theorem virtual_V_row (N : ℕ) (Z : ℝ) (hit : State (I Z)) {h : ℝ} (hh : 64 ≤ h) :
    virtualSurvival N Z*lowV (h*activeCount N Z hit)-eh h ≤
      trace (r Z) (fun s => Density.row (r Z) (active N Z) hit s*lowV (h*occupation ∅ s)) := by
  have he : 0 ≤ eh h := by unfold eh; positivity
  have hmask := trace_row_masked_observable N Z hit (fun k => lowV (h*k))
  have h1 := Density.trace_row (r Z) (r_pos Z) (active N Z) hit
  rw [← hmask,← mul_one (eh h),← h1,← trace_mul_const,← trace_sub]
  apply trace_mono _ (r_pos Z)
  intro s
  have hr := Density.row_nonneg (r Z) (r_pos Z) (active N Z) hit s
  by_cases hs : virtualZero N Z s
  · simp only [virtualMask_eq,ite_eq_left hs,mul_one]
    have hp := mul_nonneg he hr
    linarith
  · simp only [virtualMask_eq,ite_eq_right hs,mul_zero,zero_mul,zero_sub]
    calc
      _ = Density.row (r Z) (active N Z) hit s*(-eh h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lowV_ge_neg_eh hh) hr

theorem virtual_F_measure (N : ℕ) (Z : ℝ) (Q : ℕ) (hN : Even N)
    {h : ℝ} (hh : 64 ≤ h) :
    trace (r Z) (fun s => actual N Z Q s*lowF (h*occupation ∅ s)) ≤
      virtualSurvival N Z*(((Q.totient:ℝ)/((N:ℝ)/6))*
        starProgression N Z Q (fun t => lowF (h*K (N-t) Z))) := by
  unfold actual at ⊢
  rw [Density.trace_measure]
  calc
    _ ≤ ∑ t ∈ range N, normWeight N Z Q t*(virtualSurvival N Z*lowF (h*activeCount N Z (hit N t Z))) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (virtual_F_row N Z (hit N t Z) hh)
        (star_nonneg (mem_range.mp ht))
    _ = _ := by
      have he : (∑ t ∈ range N, normWeight N Z Q t*(virtualSurvival N Z*lowF (h*activeCount N Z (hit N t Z)))) =
          virtualSurvival N Z*(∑ t ∈ range N, normWeight N Z Q t*lowF (h*activeCount N Z (hit N t Z))) := by
        rw [mul_sum]; apply sum_congr rfl; intro t ht; ring
      rw [he,← active_observable_trace N Z Q (fun k => lowF (h*k))]
      rw [Second.Rows.trace_to_starProgression (N:=N) (Q:=Q) (Z:=Z) hN (fun k => lowF (h*k))]

theorem virtual_V_measure (N : ℕ) (Z : ℝ) (Q : ℕ) (hN : Even N)
    {h : ℝ} (hh : 64 ≤ h) :
    virtualSurvival N Z*(((Q.totient:ℝ)/((N:ℝ)/6))*
        starProgression N Z Q (fun t => lowV (h*K (N-t) Z))) -
        eh h*(∑ t ∈ range N, normWeight N Z Q t) ≤
    trace (r Z) (fun s => actual N Z Q s*lowV (h*occupation ∅ s)) := by
  unfold actual at ⊢
  rw [Density.trace_measure]
  have hl := sum_le_sum (s:=range N) fun t ht =>
    mul_le_mul_of_nonneg_left (virtual_V_row N Z (hit N t Z) hh) (star_nonneg (Z:=Z) (Q:=Q) (mem_range.mp ht))
  have he : (∑ t ∈ range N, normWeight N Z Q t*(virtualSurvival N Z*lowV (h*activeCount N Z (hit N t Z))-eh h)) =
      virtualSurvival N Z*(∑ t ∈ range N, normWeight N Z Q t*lowV (h*activeCount N Z (hit N t Z)))-
        eh h*(∑ t ∈ range N, normWeight N Z Q t) := by
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro t ht <;> ring
  rw [he,← active_observable_trace N Z Q (fun k => lowV (h*k)),
    Second.Rows.trace_to_starProgression (N:=N) (Q:=Q) (Z:=Z) hN (fun k => lowV (h*k))] at hl
  exact hl

end Second.Rows.ActualDensity



