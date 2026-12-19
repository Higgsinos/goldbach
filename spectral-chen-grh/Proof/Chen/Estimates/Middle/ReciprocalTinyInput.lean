import Chen.Estimates.Middle.ReciprocalTinyMin
import Chen.Estimates.Middle.ReciprocalTinyShape
import SpectralChen.Transfer.GlobalResolventLowerRows
import SpectralChen.Prime.GlobalLowerTransfer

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
open SignedReflection.Reciprocal.Small (mem_seven_four)

lemma input (G : GRH) (hr : r ∈ rows) (hj : 156 ≤ j)
    (hx : (r.iz:ℝ)/128 ≤ j/32) (hx' : (j:ℝ)/32 ≤ r.left/5)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Lower.Input (cell hr) N (P (j/32)) (scale N (cell hr)) (val r.m) := by
  let c := cell hr
  have h₀ := shape hr
  have hz : 4 ≤ c.Z := h₀.zmin
  have hcut : 2 ≤ c.z := by unfold Cell.z;linarith only [hz,add_one_le_exp c.Z]
  have he := P_seven_nodup (j/32)
  have hw := hx'.trans h₀.leftlong
  have ht : c.Z ≤ c.Y-c.h := hx.trans hw
  have hξ : 4 ≤ (j:ℝ)/32 := h₀.zmin.trans hx
  have hpr : ∀ p, p ∈ P (j/32) ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (j/32) :=
    fun _ => mem_seven_four hξ
  have hmass := (row_bound G hr (fits hr) hn hu).1
  rw [← S09.Row.val_eq,mul_comm] at hmass
  have h₁ : c.b ≤ 1.05 * log N :=
    h₀.height.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have h₂ : 3.6 ≤ log N * v (P (j/32) ++ seven) := by
    have hh : 5*((j:ℝ)/32) ≤ log N := by linarith only [hx',hl]
    linarith only [vmin G hj,mul_le_mul_of_nonneg_right hh (vpos hξ).le]
  refine ⟨hn,by linarith only [hl,h₀.base],h₁,h₀.mass,hcut,ht,he,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,
    h₂,scale_pos c hz N,hmass,?_⟩
  have hy : c.Y < log N := h₀.short.trans_le hl
  exact Lower.refined_survival (c:=c) hu hz h₀.high hy c.hpos.le hx hw hcut ht he
    (P_seven_nodup c.Z) hpr (fun _ => mem_seven_four hz)

lemma group (hv : Lower.valid z = true)
    (hj : r.iz ≤ 4*j) (hj' : 20*j ≤ r.lo) (hH : r.hi ≤ 128*z.H)
    (hG : 256*z.G+r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d) :
    (r.iz:ℝ)/128 ≤ j/32 ∧ (j:ℝ)/32 ≤ r.left/5 ∧ (r.hi:ℝ)/128 ≤ z.H ∧
    (z.G:ℝ)/z.d ≤ r.time-r.hi/128+2*(r.iy/128) ∧ 0 < val z.m := by
  have h₁ : (r.iz:ℝ) ≤ 4*j := by exact_mod_cast hj
  have h₂ : 20*(j:ℝ) ≤ r.lo := by exact_mod_cast hj'
  have h₃ : (r.hi:ℝ) ≤ 128*z.H := by exact_mod_cast hH
  have h₄ : 256*(z.G:ℝ)+r.hi*2*z.d ≤ ((r.lo:ℝ)+4*r.iy)*z.d := by exact_mod_cast hG
  obtain ⟨hm,hd,-⟩ := Lower.valid_spec z hv
  refine ⟨by linarith only [h₁],?_,by linarith only [h₃],?_,?_⟩
  · unfold S09.Row.left;linarith only [h₂]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hd),S09.Row.time]
    linarith only [h₄]
  · rw [S09.Row.val_eq];positivity

lemma quote (G : GRH) (hr : r ∈ rows) (hx : (r.iz:ℝ)/128 ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hH : (r.hi:ℝ)/128 ≤ z.H) (hG : (z.G:ℝ)/z.d ≤ r.time-r.hi/128+2*(r.iy/128))
    (hz : 0 < val z.m) (hW : r.s ≤ z.W) (hm : z.m ≤ r.m)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Lower.PriceInput (cell hr) N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m)
      (val r.m) := by
  let c := cell hr
  have h := shape hr
  have hmass := (row_bound G hr (fits hr) hn hu).2
  rw [← S09.Row.val_eq] at hmass
  have hξ : 4 ≤ ξ := h.zmin.trans hx
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  have hz' : 4 ≤ c.Z := h.zmin
  have hz₃ : 3 ≤ c.z := by unfold Cell.z;linarith only [hz',add_one_le_exp c.Z]
  exact ⟨by linarith only [h.base,hl],hH,hu,ht,by linarith only [hξ,add_one_le_exp ξ],
    hx'.trans h.leftlong,fun _ hp => ((mem_seven_four hξ).mp hp).2.2,
    hmass.trans (val_mono hW),(price G hr N).1,
    hG,hz,val_mono hm,hz₃,(price G hr N).2⟩

lemma read {c : Cell} {a M : ℝ} {W : Bounds}
    (h : Lower.Input c N (P ξ) (a*V N c.z/v (P c.Z ++ seven)) M)
    (hz : 4 ≤ c.Z) (hx : c.Z ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ c.b) (ha : 42 ≤ r.left)
    (hb : c.b ≤ 56) (hz' : c.Z ≤ r.left/10) (hk : 0 < z.K)
    (hc : Covers (reflectedSample c N (P ξ) 1 (a*V N c.z/v (P c.Z ++ seven)))
      (M/0.2814) r.time (1/z.K) [] (P ξ ++ seven) W) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      a*v (P ξ ++ seven)/v (P c.Z ++ seven)*M*(1+(W (r.k z)).1) + 1/10^9 := by
  have hr := h.triple_bound hn ha hl hu hb hz' hx'
    (fun _ hp => ((mem_seven_four (hz.trans hx)).mp hp).2.2) hc (r.k_fit hk)
  rw [add_comm]
  apply hr.trans
  apply add_le_add le_rfl
  apply le_of_eq
  have hv := V_pos N c.z
  have hw := vpos hz
  field_simp

end SignedReflection.Reciprocal.S45
