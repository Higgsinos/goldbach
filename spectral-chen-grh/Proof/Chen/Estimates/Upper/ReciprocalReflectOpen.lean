import Chen.Estimates.Upper.ReciprocalReflectRead
import SpectralChen.Transfer.GlobalResolventEntry

noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
set_option maxHeartbeats 1300000
variable {r : Row} {z : OpeningGroup} {N : ℕ}

lemma quote (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    PriceInput (r.cell hr) N (P (r.ξ z)) (r.ξ z) r.time z.H (val z.W) (z.G/z.d) (val z.m)
      (val r.m) := by
  obtain ⟨hx,_,hw⟩ := ξ_mem hr e.hk
  have hm := (row_bound G hr (r.fits hr) hn hu).2
  rw [←Row.val_eq] at hm
  have h₀ := r.shape hr
  have hv := (row_sound hr).1
  have hlo : 35.8 ≤ (r.cell hr).lo := (hv.r_low (r.fits hr)).trans_eq (hv.r_eq (r.fits hr))
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  exact PriceInput.of_grh G.complete (by linarith only [hl,h₀.small]) e.hi hu ht
    (cut_big hx) hw (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2)
    (hm.trans e.upper) rfl hlo h₀.order h₀.span e.gap e.hm e.lower

lemma initial_cap (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    let D := reflectedSample (r.cell hr) N (P (r.ξ z)) 1 (scale N (r.cell hr))
    let s := val r.m / 0.2814
    0 < s ∧ Covers D s r.time (1/z.K) (outerList (r.ξ z)) opening
      (view z.n 1.007 (z.initial true)) ∧ Cap D s 1.007 (P (r.ξ z) ++ seven) := by
  have h := input G hr e.hk hn hl hu
  have p := quote G hr e hn hl hu
  have hξ := (ξ_mem hr e.hk).1
  exact ⟨div_pos (e.hm.trans_le e.lower) (by norm_num),
    OpeningGroup.reflected_initial hv hi h p (SpectralChen.Lanes.split hξ),
    h.finite_product_cap.cap_bound⟩

end SignedReflection.Reciprocal.S09
