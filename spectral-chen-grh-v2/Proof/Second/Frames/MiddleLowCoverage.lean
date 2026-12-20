import Second.Frames.MiddleExactAll0
import Second.Early.FortyCoverage

/-! The reflected fee records share the actual short-cell endpoints.
Every row in the forty-two through fifty-six coverage reads exactly one
upper fee, with the same inactive ordinary credit. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SignedReflection.Targets Second.Early

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem forty_exact_lookup : groups45.all (fun g=>g.rows.all (fun q=>ExactMiddleRow.allLowRows.any (fun r=>decide
    (r.lo=q.lo ∧ r.hi=q.hi ∧ r.iz=q.Z ∧ r.iy=q.Y ∧ r.fee≤q.reflection+2500000000))))=true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem forty_reflected_fee (G : GRH) (N : ℕ) (g : Group45) (row : Row45) (hg : g∈groups45) (hr : row∈g.rows)
    (hN : 0<N) (he : Even N) (hl : (row.lo:ℝ)/128≤log N) (hu : log N<(row.hi:ℝ)/128) :
    let c:=actualCell45 N g row hg hr hN hl hu
    c.F₃≤(row.reflection:ℝ)/10^12+0.0025+inactiveMark N c.Z c.Y/2 := by
  dsimp only
  let c:=actualCell45 N g row hg hr hN hl hu
  have h:=List.all_eq_true.mp (List.all_eq_true.mp forty_exact_lookup g hg) row hr
  obtain ⟨r,hm,hfit⟩:=List.any_eq_true.mp h
  obtain ⟨hlo,hhi,hZ,hY,hfee⟩:=of_decide_eq_true hfit
  have ⟨hgood,hsource⟩:=ExactMiddleRow.allLowRows_checked r hm
  have hcu : c.Bstar=((N:ℝ)/6)*SpectralChen.Intervals.Rows.V N (exp c.Z) := by
    exact congrArg (fun v : ℝ => (N:ℝ)/6*v) (Second.Flow.activeSurvival_eq_V N c.Z)
  have hf:=r.reflected_row G MiddlePrefix.allLow_valid hgood hsource hN (even_iff_two_dvd.mp he) c
    (by simpa [hlo] using hl) (by simpa [hhi] using hu.le) (by simp [c,actualCell45,shortCell,hZ])
    (by simp [c,actualCell45,shortCell,hY]) (by simp [c,actualCell45,shortCell,hhi]) hcu
  have hh : r.hi≤67*128 := by
    rw [hhi]
    have h:=(geometry45 hg hr).2.1
    omega
  have hfee' : (r.fee:ℝ)≤row.reflection+2500000000 := by exact_mod_cast hfee
  simp only [hh,ite_true] at hf
  norm_num [middleScale] at hf ⊢
  linarith only [hf,hfee']

end
end Second.Frames

