import Chen.Estimates.Middle.ReciprocalSmallGroup

noncomputable section
namespace SignedReflection.Reciprocal.S08
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_le_V_base)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
set_option maxHeartbeats 1500000
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}

theorem reflected (G : GRH) (hr : r ∈ rows) (hv : Middle.valid z = true)
    (hi : Middle.certificate z = true) (hk : z.K=32)
    (ha : Middle.accept z true m R = true) (hle : j ≤ R)
    (hd : r.k z < z.n) (hp : pays (extra z.K j) = true)
    (hj : r.iz ≤ 4*j) (hj' : 20*j ≤ r.lo) (hH : r.hi ≤ 128*z.H)
    (hG : 256*z.G+r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d)
    (hW : r.s ≤ z.W) (hm : z.m ≤ r.m)
    (hn : 4 ≤ N) (hl : (r.lo:ℝ)/128 ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      Middle.surcharge (r.hi/128) (r.iz/128)*v (P (j/32) ++ seven)/v (P (r.iz/128) ++ seven)*
        val r.m*(1+val (fetch (Middle.terminal z true m j).u (r.k z))) + 1/10^9 := by
  obtain ⟨hx,hx',hH',hG',hz⟩ := group hv hj hj' hH hG
  have h := shape hr
  have hξ : 4.875 ≤ (j:ℝ)/32 := by linarith only [hx,h.zmin]
  have ht : r.time ≤ z.H/2 := by rw [S09.Row.time]; linarith only [hH',hu,hl]
  have hN : 0 < N := by omega
  have p := input G hr hx hx' hN hl hu
  have q := quote G hr hx hx' hH' hG' hz hW hm hN hl hu
  have hs := div_pos (hz.trans_le (val_mono hm)) (by norm_num : (0:ℝ)<0.2814)
  have hc := Middle.reflected_initial (key:=1) hv hi p q (split_base hξ)
  have he : (j:ℝ)/32 = (j:ℝ)/z.K := by rw [hk];norm_num
  have htrans := Middle.transfer (ref := true) G hv hi (by rw [hk]) hξ he ht ha hle hp hs hc
    p.finite_product_cap.cap_bound
  have hread := read (a:=Middle.surcharge (r.hi/128) (r.iz/128)) (c:=cell hr)
    p (by exact (show 4.875 ≤ (r.iz:ℝ)/128 by linarith only [h.zmin])) hx hx' hn hl hu
    (by linarith only [h.base]) h.high h.zmax (by omega : 0 < z.K) htrans
  rw [Middle.result,view_at _ _ hd] at hread
  rw [fetch_lane]
  exact hread

#print axioms reflected
end SignedReflection.Reciprocal.S08
