import SpectralChen.Transfer.GlobalResolventEntry
import SpectralChen.Clocks.GlobalLaneTransfer
import SpectralChen.Transfer.GlobalResolventOrdinary

/-! Ordinary readings on an actual S09 row. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09 SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock (P)
open SpectralChen.Intervals.Rows (V V_pos)
open Real SignedStep

theorem ordinary_row {r : Row} (hr : r ∈ rows) {N : ℕ} (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) {W : Bounds}
    (htransfer : Transfer N (r.iz/128) (r.lo/256) (s09Group (groupIndex r)) W) :
    let z := s09Group (groupIndex r)
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.lo*z.K/256)
      (r.iy*z.K/128) z W := by
  intro z
  obtain ⟨hi,h⟩ := row_entry hr
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Corrections.Geometry N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,he,G,OpeningGroup.all_valid _ hi,OpeningGroup.all_checked _ hi,
    hb.trans h.hi,by linarith only [ha],by linarith only [h.sum,hz],
    h.i_eq,h.j_eq,htransfer⟩

theorem group_dvd {i : ℕ} (hi : i < 10) : (s09Group i).K ∣ 32 := by
  interval_cases i <;> decide +kernel

theorem ordinary_result {r : Row} (hr : r ∈ rows) {N : ℕ} (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) {m R : ℕ} :
    let z := s09Group (groupIndex r)
    let u := r.iz*z.K/128
    Lanes.accept z false m R = true → u ≤ R → Lanes.pays (Grid.extra z.K u) = true →
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.lo*z.K/256)
      (r.iy*z.K/128) z (Lanes.result z false m u) := by
  intro z u hv hle hp
  obtain ⟨hi,h⟩ := row_entry hr
  apply ordinary_row hr hn he G ha hb
  intro q h₀ hc
  have hmax : (r.lo:ℝ)/256 ≤ z.H/2 := by
    change (r.lo:ℝ)/256 ≤ ((s09Group (groupIndex r)).H:ℝ)/2
    linarith only [ha,hb,h.hi]
  exact Lanes.transfer G (OpeningGroup.all_valid _ hi) (OpeningGroup.all_checked _ hi)
    (group_dvd hi) h.zmin h.z_eq.symm hmax hv hle hp (by norm_num) h₀ hc

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.ordinary_result
#print axioms SpectralChen.Resolvent.Finite.ordinary_row
