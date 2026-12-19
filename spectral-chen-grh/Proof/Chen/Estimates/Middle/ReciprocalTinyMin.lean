import Chen.Estimates.Middle.ReciprocalSmallEuler
import Chen.Estimates.Middle.ReciprocalTinyRebate
import Chen.Estimates.Middle.ReciprocalTinyRead
import Chen.Estimates.Middle.ReciprocalSmallGroup

noncomputable section
namespace SignedReflection.Reciprocal.S45
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_lower)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
set_option maxHeartbeats 1500000
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}
open Small (points v_checked v_V mem_seven_four)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem good : ∀ i : Fin 316, 156 ≤ i.val →
    points.any (fun t => decide (t.i=i.val ∧ 7200000000*32 ≤ i.val*t.r)) = true := by decide +kernel

lemma vmin (G : GRH) (hj : 156 ≤ j) :
    0.72 ≤ (j:ℝ)/32 * v (P (j/32) ++ seven) := by
  rcases lt_or_ge j 316 with h|h
  · obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (good ⟨j,h⟩ hj)
    obtain ⟨he,hu⟩ := of_decide_eq_true h
    change t.i = j at he
    have hh : (7200000000:ℝ)*32 ≤ (j:ℝ)*t.r := by exact_mod_cast hu
    have hp : (156:ℝ) ≤ j := by exact_mod_cast hj
    have hv := v_checked ht (show 4 ≤ (j:ℝ)/32 by linarith) (by rw [he])
    linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) j)]
  have hp : (316:ℝ) ≤ j := by exact_mod_cast h
  have hv := v_lower G (show 9.875 ≤ (j:ℝ)/32 by linarith)
  rw [div_le_iff₀ (by linarith : (0:ℝ)<j/32)] at hv
  linarith only [hv]

lemma vpos (hx : 4 ≤ ξ) : 0 < v (P ξ ++ seven) :=
  (prob_range (N:=1) (P_seven_nodup ξ) (fun _ hp => ((mem_seven_four hx).mp hp).2.1)).2.2

def scale (N : ℕ) (c : Cell) := Middle.refined N c.Z c.Y * V N c.z/v (P c.Z ++ seven)

lemma scale_pos (c : Cell) (hc : 4 ≤ c.Z) (N : ℕ) : 1 ≤ scale N c := by
  rw [scale,le_div_iff₀ (vpos hc),one_mul]
  have h : 1 ≤ Middle.refined N c.Z c.Y := by
    have h := Middle.rebate_nonneg N c.Z c.Y
    unfold Middle.refined
    linarith only [h,exp_pos (-c.Z)]
  exact (v_V hc N).trans (le_mul_of_one_le_left (V_pos N c.z).le h)

end SignedReflection.Reciprocal.S45
