import Chen.Intervals.S03.S03Debit

/-! The positivity comparison is uniform in both reflection ranges.
The unused slack in the count pays for conversion to cardinality. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Intervals.Rows (V B B_pos correction tripleWeight
   representationWeight comparison cutoffs_of_log)
open SignedReflection.Packets.Quantitative (Rstar weight_card numerical)
open Real SignedReflection.Targets
set_option maxHeartbeats 1400000
variable {r : Row} {N : ℕ}

namespace Scene
variable (h : Scene r N)
include h

theorem cutoffs :
    1 ≤ exp r.Z ∧ exp r.Z ≤ exp r.Y ∧ (N:ℝ) ≤ exp r.Z * exp r.Y^3 := by
  apply cutoffs_of_log h.hn h.lengths.2.2 (h.lengths.1.trans r.T_le)
  have hc : (r.hi:ℝ) ≤ 25*(r.iz+3*r.iy) := by exact_mod_cast h.cover
  unfold Z Y
  linarith only [h.hb,hc]

theorem retained (G : GRH) (hT : tripleWeight .first N (exp r.Z) (exp r.Y) ≤
    B .first N (exp r.Z)*r.refund) :
    0.001 * B .first N (exp r.Z) ≤ representationWeight .first N (exp r.Z) := by
  have hf := comparison (w:=.first) h.cutoffs
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hf
  have hb := mul_le_mul_of_nonneg_left h.toConditions.budget (B_pos h.hn .first (exp r.Z)).le
  linarith only [h.minimum G,h.cost_bound G,hT,hf,hb]

theorem result (G : GRH) (hT : tripleWeight .first N (exp r.Z) (exp r.Y) ≤
    B .first N (exp r.Z)*r.refund) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hl := h.log_bounds.1
  have hn : 0 < N := by have := h.hn; omega
  apply numerical (density:=V N (exp r.Z)) (Nat.cast_pos.mpr hn) (by linarith)
  · have hv := mul_le_mul (h.toConditions.rate N) hl (by norm_num)
      (h.toConditions.base_pos.le.trans (h.toConditions.rate N))
    linarith only [hv,h.toConditions.base_min]
  have hh := (h.retained G hT).trans (weight_card N _)
  change 0.000970388 * B .first N (exp r.Z) ≤ _
  linarith only [hh,B_pos h.hn .first (exp r.Z)]

end Scene
#print axioms Scene.result
end SignedReflection.Reciprocal.Micro.Row
