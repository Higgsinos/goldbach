import Second.Frames.TraceLogMoment
import Second.Frames.TraceConstants

/-! A logarithmic lower bound for the full physical column trace.
No asymptotic prime density is used in this positive arithmetic estimate. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem column_trace_lower {K N U : ℕ} (hKN : 0 < K*N) (heven : 2 ∣ K*N)
    (h3 : 3 ∣ K) (h5 : 5 ∣ K) (hU : 1 ≤ U) :
    densityProduct (K*N).primeFactors * traceEuler (eligible K N U) *
      (log U-1) ≤ columnMass (labels K N U) colH := by
  let P := eligible K N U
  let J := labels K N U
  let D := (K*N).primeFactors
  let ρ := densityProduct D
  have hP (p : ℕ) (hp : p ∈ P) : 3 ≤ p := (mem_filter.mp hp).2.2.1
  have hρ : 0 ≤ ρ := densityProduct_nonneg (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hE := traceEuler_pos hP
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hsingle (r : Finset ℕ) (hr : r ∈ J) :
      ρ*(traceWeight r*(log U-log (level r))) ≤
      (labelWeight r/(level r:ℝ))*coprimeH D (U/level r) := by
    have hrl := label_level_pos hr
    have hrl' : (0:ℝ)<level r := by exact_mod_cast hrl
    have hh := coprimeH_lower D (U/level r)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hdiv : (U:ℝ)/(level r:ℝ) ≤ ((U/level r:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ hrl']
      have hn : U < (U/level r+1)*level r :=
        (Nat.div_lt_iff_lt_mul hrl).mp (Nat.lt_succ_self _)
      exact_mod_cast hn.le
    have hlog := log_le_log (div_pos hU' hrl') hdiv
    rw [Real.log_div hU'.ne' hrl'.ne'] at hlog
    have hh' := (mul_le_mul_of_nonneg_left hlog hρ).trans hh
    have htw := traceWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) hP
    rw [traceWeight_eq hr]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh' htw
  have hmain := (sum_le_sum hsingle).trans (column_convolution hKN heven)
  rw [← mul_sum] at hmain
  have htail : (∑ r ∈ P.powerset, traceWeight r*(log U-log (level r))) ≤
      ∑ r ∈ J, traceWeight r*(log U-log (level r)) := by
    have hs : J ⊆ P.powerset := filter_subset _ _
    refine sum_le_sum_of_subset_of_nonpos hs (fun r hr hnot => ?_)
    have he : U < level r := Nat.lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hr,h⟩))
    have hlog : log U ≤ log (level r) := log_le_log hU' (by exact_mod_cast he.le)
    exact mul_nonpos_of_nonneg_of_nonpos (traceWeight_nonneg (mem_powerset.mp hr) hP) (sub_nonpos.2 hlog)
  have hbelow := (mul_le_mul_of_nonneg_left htail hρ).trans hmain
  have hsum : (∑ r ∈ P.powerset, traceWeight r*(log U-log (level r))) =
      traceEuler P * (log U-∑ p ∈ P, lossTerm p) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, traceWeight_total, traceEuler_logmoment hP,
      lossTerm, mul_sub]
  rw [hsum] at hbelow
  have hP' : P ⊆ Icc 7 U := by
    intro p hp
    exact mem_Icc.mpr ⟨eligible_ge_seven h3 h5 hp, by simpa using (mem_filter.mp hp).1⟩
  have hL := lossTerm_total P hP'
  have hs := mul_le_mul_of_nonneg_left (show log U-1 ≤ log U-∑ p∈P,lossTerm p by linarith) hE.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs hρ).trans hbelow

end
end Second.Frames
