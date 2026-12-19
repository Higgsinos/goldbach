import Chen.Estimates.Upper.ReciprocalReflectInput
import SpectralChen.Reflection.GlobalOrderedGridUpper

noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets SpectralChen.SignedStep
set_option maxHeartbeats 1300000
variable {r : Row} {z : OpeningGroup} {N : ℕ} {A ξ M : ℝ}

lemma scale_ratio (G : GRH) (c : Cell) (hz : 9.875 ≤ c.Z) (hx : 19 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.001*0.743/0.738*M*c.Z/ξ*(1+A) := by
  have hp : 0 < c.Z := by linarith
  have hξ : 0 < ξ := by linarith
  have hv := V_pos N c.z
  have hw := vpos G hz
  have hb : v (P ξ ++ seven) / v (P c.Z ++ seven) ≤ (0.743/ξ)/(0.738/c.Z) :=
    div_le_div₀ (by positivity) (Grid.v_upper G hx) (by positivity) (Grid.v_lower G hz)
  calc
    _ = 1.001*(v (P ξ ++ seven) / v (P c.Z ++ seven))*M*(1+A) := by
      unfold scale
      field_simp
    _ ≤ 1.001*((0.743/ξ)/(0.738/c.Z))*M*(1+A) := by gcongr
    _ = _ := by field_simp

lemma triple_read (G : GRH) (hr : r ∈ rows) (hk : 0 < z.K)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hx : 19 ≤ r.ξ z) {W : Bounds}
    (hc : Covers (reflectedSample (r.cell hr) N (P (r.ξ z)) 1 (scale N (r.cell hr)))
      (val r.m/0.2814) r.time (1/z.K) [] (P (r.ξ z) ++ seven) W)
    (ha : 0 ≤ A) (hW : (W (r.k z)).1 ≤ A) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      1.001*0.743/0.738*val r.m*(r.iz/128)/(r.ξ z)*(1+A) + 1/10^9 := by
  let c := r.cell hr
  have h := input G hr hk (by omega : 0 < N) hl hu
  have h₀ := r.shape hr
  have hz : 9.875 ≤ c.Z := (row_sound hr).1.low (r.fits hr)
  have hξ := (ξ_mem hr hk).1
  have h₁ := h.triple_bound hn h₀.small hl hu h₀.upper h₀.short (r.ξ_fit hk hr).2
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2) hc (r.k_fit hk)
  have hm := val_nonneg r.m
  have hs := scale_pos G c hz N
  have hp := vpos G hξ
  have hv := V_pos N c.z
  rw [add_comm]
  apply h₁.trans
  apply add_le_add le_rfl
  apply le_trans _ (scale_ratio G c hz hx hm ha N)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hW)
    (mul_nonneg (mul_nonneg (zero_le_one.trans hs) hp.le) hm)) hv.le

end SignedReflection.Reciprocal.S09
