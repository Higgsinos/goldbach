import Second.Early.ShortBesselCertified
import Second.Early.ShortBesselKeys
import Second.Frames.ShortFinal
import Second.Early.MicroCell
import Second.Flow.InfiniteMarks

/-! Reading a verified short-frame Bessel row against the same physical
cell and normalization as the ordinary signed spectral price. -/
namespace Second.Early
noncomputable section
open Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open SpectralChen.Intervals.Rows (V)
open scoped Classical

theorem late03_reflected_fee (G : GRH) (N : ℕ) (g : Group03) (row : Row03)
    (hg : g∈groups03) (hr : row∈g.rows) (hN : 0<N) (he : Even N)
    (hl : (row.lo:ℝ)/400≤log N) (hu : log N<(row.hi:ℝ)/400)
    (hlo : 11650≤row.lo) : (actualCell03 N g row hg hr hN hl hu).F₃≤(row.reflection:ℝ)/10^10 := by
  obtain ⟨r,hmem,hlo',hhi,hiz,hiy,hfee⟩ := ShortBesselRows.for_actual_row hg hr hlo
  obtain ⟨p,hp,hpLo,hpHi,hpZ,hpY,hpS,hpT,hpJ,hpB,hpM⟩ := ShortBesselRows.for_source hmem
  have hm : Second.Frames.shortSourceMatches r p :=
    ⟨hpLo.symm,hpHi.symm,hpZ.symm,hpY.symm,hpM.symm,hpS.symm,hpT.symm,hpJ.symm,hpB.symm⟩
  let c := actualCell03 N g row hg hr hN hl hu
  have ha : (r.a:ℝ)≤log N := by unfold ShortBesselRow.a; push_cast; rwa [hlo']
  have hb : log N≤(r.b:ℝ) := by unfold ShortBesselRow.b; push_cast; rw [hhi]; exact hu.le
  have hcB : c.b=(r.b:ℝ) := by unfold ShortBesselRow.b; push_cast; rw [hhi]; rfl
  have hcZ : c.Z=(r.Z:ℝ) := by unfold ShortBesselRow.Z; push_cast; rw [hiz]; rfl
  have hcY : c.Y=(r.Y:ℝ) := by unfold ShortBesselRow.Y; push_cast; rw [hiy]; rfl
  have hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z) := by
    change ((N:ℝ)/6)*activeSurvival N c.Z=_
    rw [activeSurvival_eq_V]
  have hh:=Second.Frames.short_reflected_read G r (ShortBesselRows.checked hmem) hp hm hN c ha hb hcB hcZ hcY hB
  rwa [hfee] at hh

end
end Second.Early
