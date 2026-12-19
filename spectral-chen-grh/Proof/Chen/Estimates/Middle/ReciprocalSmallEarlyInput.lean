import Chen.Estimates.Middle.ReciprocalSmallGroup
import Chen.Estimates.Middle.ReciprocalSmallEarlyShape
import SpectralChen.Transfer.GlobalResolventMiddleRebate
import SpectralChen.Prime.GlobalEarlierTransfer

noncomputable section
namespace SignedReflection.Reciprocal.S67
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_le_V_base)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
set_option maxHeartbeats 1500000
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}
open S08 (vmin vpos)

def scale (N : ℕ) (c : Cell) := Middle.refined N c.Z c.Y * V N c.z/v (P c.Z ++ seven)

lemma scale_pos (c : Cell) (hc : 4.875 ≤ c.Z) (N : ℕ) : 1 ≤ scale N c := by
  rw [scale,le_div_iff₀ (vpos hc),one_mul]
  have h : 1 ≤ Middle.refined N c.Z c.Y := by
    have h := Middle.rebate_nonneg N c.Z c.Y
    unfold Middle.refined
    linarith only [h,exp_pos (-c.Z)]
  exact (v_le_V_base hc N).trans (le_mul_of_one_le_left (V_pos N c.z).le h)

lemma input (G : GRH) (hr : r ∈ rows) (hx : (r.iz:ℝ)/128 ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Middle.Input (cell hr) N (P ξ) (scale N (cell hr)) (val r.m) := by
  let c := cell hr
  have h₀ := shape hr
  have hz : 4.875 ≤ c.Z := h₀.zmin
  have hcut : 2 ≤ c.z := by unfold Cell.z;linarith only [hz,add_one_le_exp c.Z]
  have he := P_seven_nodup ξ
  have hw := hx'.trans h₀.leftlong
  have ht : c.Z ≤ c.Y-c.h := hx.trans hw
  have hξ : 4.875 ≤ ξ := by linarith only [hx,h₀.zmin]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => mem_P_base hξ
  have hmass := (row_bound G hr hn hu).1
  rw [← S09.Row.val_eq,mul_comm] at hmass
  have h₁ : c.b ≤ 1.05 * log N :=
    h₀.height.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  refine ⟨hn,by linarith only [hl,h₀.base],h₁,h₀.mass,hcut,ht,he,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,
    vmin G (by linarith only [hl,h₀.base]) hξ (by linarith only [hx',hl]),
    scale_pos c (by linarith) N,hmass,?_⟩
  have hy : c.Y < log N := by
    change (r.iy:ℝ)/128 < log N
    linarith only [hl,h₀.base,h₀.high,h₀.order,h₀.zmin]
  exact Middle.refined_survival (c:=c) hu hz h₀.high hy c.hpos.le hx hw hcut ht he
    (P_seven_nodup c.Z) hpr (fun _ => mem_P_base (by linarith))

end SignedReflection.Reciprocal.S67
