import Second.Rows.Activation
import Second.Rows.ActualBand

/-! Normalized scalar readings from the full spectral support. The
virtual-coordinate error is paid using the actual total progression mass. -/
noncomputable section
namespace Second.Rows.ActualDensity
open Finset Real
open scoped Classical
open Second.Flow
open SpectralChen.Intervals.Rows.Quadratic

theorem normWeight_mass {N Q : ℕ} {Z : ℝ} (hN : 0 < N) (hQ : 0 < Q) :
    (∑ t ∈ range N, normWeight N Z Q t) ≤ (3/2)*log N := by
  let a : ℝ := (Q.totient:ℝ)/((N:ℝ)/6)
  have ha : 0 ≤ a := by unfold a; positivity
  let E := deletedBases N Z Q
  have he : (∑ t ∈ range N, normWeight N Z Q t) =
      a*ap N Q (SpectralChen.Intervals.Rows.Quadratic.starWeight N E) := by
    unfold ap
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    unfold normWeight a
    rw [starWeightQ_eq N Z Q hN hQ]
    by_cases h : Q ∣ N-t <;> simp [h,E]
  rw [he]
  have hh := SpectralChen.Resolvent.integer_ap_cap hQ N E
  have hφ : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ a*((N:ℝ)/Q*(log N/4)) := mul_le_mul_of_nonneg_left hh ha
    _ = (3/2)*log N*((Q.totient:ℝ)/Q) := by unfold a; field_simp [hq.ne',hn.ne']; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hq).mpr hφ)

theorem full_trace_F_eq (N : ℕ) (Z : ℝ) (Q : ℕ) (h : ℝ) :
    centered (r Z) (actual N Z Q) (observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1)) =
      trace (r Z) (fun s => actual N Z Q s*lowF (h*occupation ∅ s))/vacant (r Z) ∅ -
      analyticC (r Z) (analyticSymbol false h) ∅ := by
  unfold centered
  have he : (fun s => (actual N Z Q s-1)*
        observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1) s) =
      fun s => actual N Z Q s*
        observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1) s -
        observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1) s := by
    funext s; ring
  rw [he,trace_sub,trace_observable (r Z) (r_pos Z)]
  have hU : (fun s => observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1) s) =
      fun s => lowF (h*occupation ∅ s)/vacant (r Z) ∅ := by
    funext s
    unfold analyticC
    rw [spectral_inversion (r Z) (r_pos Z)]
    simp [analyticSymbol]
  have htrace : trace (r Z) (fun s => actual N Z Q s*
        observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1) s) =
      trace (r Z) (fun s => actual N Z Q s*lowF (h*occupation ∅ s))/vacant (r Z) ∅ := by
    simp_rw [congrFun hU]
    unfold trace
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro s _
    ring
  rw [htrace]

theorem full_trace_V_eq (N : ℕ) (Z : ℝ) (Q : ℕ) (h : ℝ) :
    centered (r Z) (actual N Z Q) (observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1)) =
      trace (r Z) (fun s => actual N Z Q s*lowV (h*occupation ∅ s))/vacant (r Z) ∅ -
      analyticC (r Z) (analyticSymbol true h) ∅ := by
  unfold centered
  have he : (fun s => (actual N Z Q s-1)*
        observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1) s) =
      fun s => actual N Z Q s*
        observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1) s -
        observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1) s := by
    funext s; ring
  rw [he,trace_sub,trace_observable (r Z) (r_pos Z)]
  have hU : (fun s => observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1) s) =
      fun s => lowV (h*occupation ∅ s)/vacant (r Z) ∅ := by
    funext s
    unfold analyticC
    rw [spectral_inversion (r Z) (r_pos Z)]
    simp [analyticSymbol]
  have htrace : trace (r Z) (fun s => actual N Z Q s*
        observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1) s) =
      trace (r Z) (fun s => actual N Z Q s*lowV (h*occupation ∅ s))/vacant (r Z) ∅ := by
    simp_rw [congrFun hU]
    unfold trace
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro s _
    ring
  rw [htrace]

/-- Read a lower F price supplied by the complete support inequality
and its actual primitive density. -/
theorem F_reading (N : ℕ) (Z : ℝ) (Q : ℕ) (hN : Even N) (hNpos : 0 < N)
    {h : ℝ} (hh : 64 ≤ h) {D E : ℝ}
    (htrace : 1-E ≤ analyticC (r Z) (analyticSymbol false h) ∅)
    (hprice : -centered (r Z) (actual N Z Q)
      (observable (r Z) (analyticC (r Z) (analyticSymbol false h)) ∅ (fun _ => 1)) ≤ D) :
    1-E-D ≤ (Q.totient:ℝ)*starProgression N Z Q (fun t => lowF (h*K (N-t) Z)) /
      (((N:ℝ)/6)*activeSurvival N Z) := by
  have hv : 0 < vacant (r Z) ∅ := by
    rw [survival_factor]
    exact mul_pos (activeSurvival_pos N Z) (virtualSurvival_pos N Z)
  have hn : (0:ℝ) < N := by exact_mod_cast hNpos
  have hvirt := virtual_F_measure N Z Q hN hh
  have hp := div_le_div_of_nonneg_right hvirt hv.le
  have hv' := (virtualSurvival_pos N Z).ne'
  have hA' := (activeSurvival_pos N Z).ne'
  rw [show virtualSurvival N Z*((Q.totient:ℝ)/((N:ℝ)/6)*
      starProgression N Z Q (fun t => lowF (h*K (N-t) Z)))/(vacant (r Z) ∅) =
      (Q.totient:ℝ)*starProgression N Z Q (fun t => lowF (h*K (N-t) Z)) /
      (((N:ℝ)/6)*activeSurvival N Z) by rw [survival_factor]; field_simp [hn.ne',hv',hA']] at hp
  rw [full_trace_F_eq] at hprice
  linarith only [htrace,hprice,hp]

/-- The full upper V price acquires only the signed virtual tail
error, proportional to the true normalized progression mass. -/
theorem V_reading (N Q : ℕ) (Z : ℝ) (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    {h : ℝ} (hh : 64 ≤ h) {U : ℝ}
    (htrace : analyticC (r Z) (analyticSymbol true h) ∅ ≤ 1)
    (hprice : centered (r Z) (actual N Z Q)
      (observable (r Z) (analyticC (r Z) (analyticSymbol true h)) ∅ (fun _ => 1)) ≤ U) :
    (Q.totient:ℝ)*starProgression N Z Q (fun t => lowV (h*K (N-t) Z)) /
      (((N:ℝ)/6)*activeSurvival N Z) ≤ 1+U+eh h*((3/2)*log N)/(vacant (r Z) ∅) := by
  have hv : 0 < vacant (r Z) ∅ := by
    rw [survival_factor]
    exact mul_pos (activeSurvival_pos N Z) (virtualSurvival_pos N Z)
  have hn : (0:ℝ) < N := by exact_mod_cast hNpos
  have hvirt := virtual_V_measure N Z Q hN hh
  have hp := div_le_div_of_nonneg_right hvirt hv.le
  have hv' := (virtualSurvival_pos N Z).ne'
  have hA' := (activeSurvival_pos N Z).ne'
  rw [sub_div,show virtualSurvival N Z*((Q.totient:ℝ)/((N:ℝ)/6)*
      starProgression N Z Q (fun t => lowV (h*K (N-t) Z)))/(vacant (r Z) ∅) =
      (Q.totient:ℝ)*starProgression N Z Q (fun t => lowV (h*K (N-t) Z)) /
      (((N:ℝ)/6)*activeSurvival N Z) by rw [survival_factor]; field_simp [hn.ne',hv',hA']] at hp
  rw [full_trace_V_eq] at hprice
  have hm := normWeight_mass (Z:=Z) hNpos hQ
  have he : 0 ≤ eh h := by unfold eh; positivity
  have hm' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm he) hv.le
  linarith only [htrace,hprice,hp,hm']

end Second.Rows.ActualDensity


