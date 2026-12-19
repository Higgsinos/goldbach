import Chen.Estimates.Upper.ReciprocalReflectOpen

/-! End-to-end reflected reading for the S09 rows. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B tripleWeight)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
set_option maxHeartbeats 1500000
variable {r : Row} {z : OpeningGroup} {N : ℕ}

theorem row_reflected (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true)
    (hd : z.K ∣ 32) (ha : accept z true (depth z) (lastProduct z) = true)
    (hidx : r.indices z = true) (hp : pays (Grid.extra z.K (r.refl z)) = true)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      1.001*0.743/0.738*val r.m*(r.iz/128)/(r.ξ z)*(1+val (r.tr z)) + 1/10^9 := by
  unfold Row.indices at hidx
  obtain ⟨_,hle,_,_,hk,hle',_,_⟩ := of_decide_eq_true hidx
  have hξ : 19 ≤ r.ξ z := by
    rw [Row.ξ,←div_eq_mul_one_div,le_div_iff₀ (Nat.cast_pos.mpr e.hk)]
    exact_mod_cast hle'
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have he : r.ξ z = (r.refl z:ℝ)/z.K := by rw [Row.ξ,←div_eq_mul_one_div]
  obtain ⟨hs,hc,hcap⟩ := initial_cap G hr e hv hi (by omega : 0 < N) hl hu
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd
    (by linarith only [hξ] : 9.875 ≤ r.ξ z) he ht ha hle hp hs hc hcap
  apply triple_read G hr e.hk hn hl hu hξ htrans (val_nonneg _)
  rw [result,view_at _ _ hk,Row.tr,Row.three,fetch_lane]

theorem reflected_of_check (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true)
    (hvf : verify z = true) (hc : r.check z = true)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      1.001*0.743/0.738*val r.m*(r.iz/128)/(r.ξ z)*(1+val (r.tr z)) + 1/10^9 := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hvf
  simp only [Row.check,Bool.and_eq_true] at hc
  exact row_reflected G hr e hv hi hvf.1.1.1 hvf.1.2 hc.1.1.1.1.1 hc.1.1.1.2 hn hl hu

end SignedReflection.Reciprocal.S09
#print axioms SignedReflection.Reciprocal.S09.reflected_of_check
