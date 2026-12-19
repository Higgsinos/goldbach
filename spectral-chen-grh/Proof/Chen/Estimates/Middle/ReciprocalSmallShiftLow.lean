import Chen.Estimates.Middle.ReciprocalSmallCapData
import Chen.Estimates.Common.ReciprocalShift

noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Intervals.Rows.Ordered.Grid
set_option maxHeartbeats 1156000

theorem enough_low : ∀ i : Fin 316, 156 ≤ i.val →
    marks.any (fun t => decide (t.i=i.val ∧ t.e≤125000000)) = true := by decide +kernel

theorem shifted_low (g : Targets.GRH) {i : ℕ} (hi : 156 ≤ i) (hi' : i < 316)
    {x : ℝ} (hx : (i:ℝ)/32 ≤ x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp ((i:ℝ)/32) < (p:ℝ) ∧ (p:ℝ) ≤ exp x) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (x/((i:ℝ)/32)) + 0.021 := by
  obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp (enough_low ⟨i,hi'⟩ hi)
  obtain ⟨he,hh⟩ := of_decide_eq_true ht'
  change t.i=i at he
  have h := cap_mark g ht
  rw [he] at h
  have hu := h x hx s hs
  have hn : (156:ℝ) ≤ i := by exact_mod_cast hi
  have he' : 128 ≤ exp ((i:ℝ)/32) := by
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<128),show (128:ℝ)=2^7 by norm_num,log_pow]
    push_cast
    linarith only [hn,log_two_lt_d9]
  have hr := reciprocal_tail (by norm_num : (0:ℝ)<127)
    (show 127 ≤ exp x by linarith only [he',exp_le_exp.mpr hx]) s
    (fun p hp => ⟨by linarith only [he',(hs p hp).2.1],(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  rw [log_div (by linarith) (by linarith)]
  unfold scale at hu
  push_cast at hu
  have ht'' : (t.e:ℝ) ≤ 125000000 := by exact_mod_cast hh
  linarith only [hr,hu,ht'',show 0 ≤ 1/exp x by positivity]

#print axioms shifted_low
end SignedReflection.Reciprocal.Small
