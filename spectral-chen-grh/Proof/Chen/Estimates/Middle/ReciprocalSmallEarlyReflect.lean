import Chen.Estimates.Middle.ReciprocalSmallEarlyInput
import SpectralChen.Transfer.GlobalResolventEarlierInitial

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

lemma quote (G : GRH) (hr : r ∈ rows) (hx : (r.iz:ℝ)/128 ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hH : (r.hi:ℝ)/128 ≤ z.H) (hG : (z.G:ℝ)/z.d ≤ r.time-r.hi/128+2*(r.iy/128))
    (hz : 0 < val z.m) (hW : 741*r.s ≤ 1000*z.W) (hm : 1265*z.m ≤ 1000*r.m)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Earlier.PriceInput (cell hr) N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m)
      (val r.m) := by
  let c := cell hr
  have h := shape hr
  have hmass := (row_bound G hr hn hu).2
  rw [← S09.Row.val_eq] at hmass
  have hξ : 4.875 ≤ ξ := by linarith only [h.zmin,hx]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  have hz' : 4.875 ≤ c.Z := h.zmin
  have hz₃ : 3 ≤ c.z := by unfold Cell.z;linarith only [hz',add_one_le_exp c.Z]
  have he₁ : 741*(r.s:ℝ) ≤ 1000*z.W := by exact_mod_cast hW
  have he₂ : 1265*(z.m:ℝ) ≤ 1000*r.m := by exact_mod_cast hm
  have hsmall : 0.741 * val r.s ≤ val z.W := by
    rw [S09.Row.val_eq,S09.Row.val_eq]
    linarith only [he₁]
  have hlarge : val z.m ≤ val r.m/1.265 := by
    rw [S09.Row.val_eq,S09.Row.val_eq]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<1.265)]
    linarith only [he₂]
  exact ⟨by linarith only [h.base,hl],hH,hu,ht,by linarith only [hξ,add_one_le_exp ξ],
    hx'.trans h.leftlong,fun _ hp => ((mem_P_base hξ).mp hp).2.2,
    (mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 0.741)).trans hsmall,
    ⟨0.465,by norm_num,le_rfl,c.T5_S06 G rfl h.ylow h.order h.right h.span⟩,
    hG,hz,hlarge,hz₃,c.spacing_S06 G h.spacing h.zmin N⟩

theorem reflected (G : GRH) (hr : r ∈ rows) (hv : Middle.valid z = true)
    (hi : Earlier.certificate z = true) (hk : z.K=32)
    (ha : Earlier.accept z true m R = true) (hle : j ≤ R)
    (hd : r.k z < z.n) (hp : pays (extra z.K j) = true)
    (hj : r.iz ≤ 4*j) (hj' : 20*j ≤ r.lo) (hH : r.hi ≤ 128*z.H)
    (hG : 256*z.G+r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d)
    (hW : 741*r.s ≤ 1000*z.W) (hm : 1265*z.m ≤ 1000*r.m)
    (hn : 4 ≤ N) (hl : (r.lo:ℝ)/128 ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      Middle.refined N (r.iz/128) (r.iy/128)*v (P (j/32) ++ seven)/v (P (r.iz/128) ++ seven)*
        val r.m*(1+val (fetch (Earlier.terminal z true m j).u (r.k z))) + 1/10^9 := by
  obtain ⟨hx,hx',hH',hG',hz⟩ := S08.group hv hj hj' hH hG
  have h := shape hr
  have hξ : 4.875 ≤ (j:ℝ)/32 := by linarith only [hx,h.zmin]
  have ht : r.time ≤ z.H/2 := by rw [S09.Row.time]; linarith only [hH',hu,hl]
  have hN : 0 < N := by omega
  have p := input G hr hx hx' hN hl hu
  have q := quote G hr hx hx' hH' hG' hz hW hm hN hl hu
  have hs := div_pos (show 0 < val r.m by linarith only [h.mass]) (by norm_num : (0:ℝ)<0.2814)
  have hc := Earlier.reflected_initial (key:=1) hv hi p q (split_base hξ)
  have he : (j:ℝ)/32 = (j:ℝ)/z.K := by rw [hk];norm_num
  have htrans := Earlier.transfer (ref := true) G hv hi (by rw [hk]) hξ he ht ha hle hp hs hc
    p.finite_product_cap.cap_bound
  have hread := S08.read (a:=Middle.refined N (r.iz/128) (r.iy/128)) (c:=cell hr)
    p (by exact (show 4.875 ≤ (r.iz:ℝ)/128 by linarith only [h.zmin])) hx hx' hn hl hu
    (by linarith only [h.base]) (by exact h.high.trans (by norm_num)) h.zmax (by omega : 0 < z.K) htrans
  rw [Earlier.result,view_at _ _ hd] at hread
  rw [fetch_lane]
  exact hread

#print axioms reflected
end SignedReflection.Reciprocal.S67
