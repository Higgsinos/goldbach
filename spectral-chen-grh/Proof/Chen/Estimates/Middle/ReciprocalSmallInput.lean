import Chen.Estimates.Middle.ReciprocalSmallShape
import Chen.Estimates.Middle.ReciprocalSmallRead
import SpectralChen.Prime.GlobalMiddleOmit
import SpectralChen.Prime.GlobalMiddleTransfer

noncomputable section
namespace SignedReflection.Reciprocal.S08
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_base v_le_V_base W_lower)
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup v_eq_W)
open Real Targets
set_option maxHeartbeats 1300000
variable {r : Row} {N : ℕ} {ξ : ℝ}

def scale (N : ℕ) (c : Cell) := Middle.surcharge c.b c.Z * V N c.z/v (P c.Z ++ seven)

lemma vmin (G : GRH) (hN : 56 ≤ log N) (hx : 4.875 ≤ ξ) (hx' : ξ ≤ log N/5) :
    3.6 ≤ log N * v (P ξ ++ seven) := by
  rw [v_eq_W]
  have h := W_lower G (show 9.875 ≤ log N/5 by linarith)
    (P ξ ++ seven).toFinset (fun p hp => by
      obtain ⟨h₁,h₂,h₃⟩ := (mem_P_base hx).mp (List.mem_toFinset.mp hp)
      exact ⟨h₁,h₂,h₃.trans (exp_le_exp.mpr hx')⟩)
  linarith only [h]

lemma vpos (hx : 4.875 ≤ ξ) : 0 < v (P ξ ++ seven) :=
  (prob_range (N:=1) (P_seven_nodup ξ) (fun p hp => ((mem_P_base hx).mp hp).2.1)).2.2

lemma scale_pos (c : Cell) (hc : 4.875 ≤ c.Z) (N : ℕ) : 1 ≤ scale N c := by
  rw [scale,le_div_iff₀ (vpos hc),one_mul]
  have h : 1 ≤ Middle.surcharge c.b c.Z := by
    have := c.bpos
    have : 0 < c.Z := by linarith
    unfold Middle.surcharge
    exact le_add_of_nonneg_right (by positivity)
  exact (v_le_V_base hc N).trans (le_mul_of_one_le_left (V_pos N c.z).le h)

lemma input (G : GRH) (hr : r ∈ rows) (hx : (r.iz:ℝ)/128 ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Middle.Input (cell hr) N (P ξ) (scale N (cell hr)) (val r.m) := by
  let c := cell hr
  have h₀ := shape hr
  have hz : 6.25 ≤ c.Z := h₀.zmin
  have hcut : 2 ≤ c.z := by unfold Cell.z;linarith only [hz,add_one_le_exp c.Z]
  have he := P_seven_nodup ξ
  have hw := hx'.trans h₀.leftlong
  have ht : c.Z ≤ c.Y-c.h := hx.trans hw
  have hξ : 4.875 ≤ ξ := by linarith only [hx,h₀.zmin]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => mem_P_base hξ
  have hmass := (row_bound G hr (fits hr) hn hu).1
  rw [← S09.Row.val_eq,mul_comm] at hmass
  have h₁ : c.b ≤ 1.05 * log N :=
    h₀.height.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  refine ⟨hn,by linarith only [hl,h₀.base],h₁,h₀.mass,hcut,ht,he,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,
    vmin G (by linarith only [hl,h₀.base]) hξ (by linarith only [hx',hl]),
    scale_pos c (by linarith) N,hmass,?_⟩
  exact Middle.reflected_survival (c:=c) hu hz h₀.high hx hw hcut ht he
    (P_seven_nodup c.Z) hpr (fun _ => mem_P_base (by linarith))

end SignedReflection.Reciprocal.S08
