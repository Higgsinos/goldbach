import Second.Frames.MiddleExactAll1
import Second.Frames.MiddleTailAll
import Second.Flow.MidFinal

/-! The exact-prefix and analytic-tail certificates both use the same
finite middle row keys as the ordinary spectral prices. Their directed
fees fit the shared combined numerical comparison. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SignedReflection.Targets Second.Flow.Compact

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem middle_exact_lookup : midFees.all (fun q=>if q.lo<76*128 then
    ExactMiddleRow.allMidRows.any (fun r=>decide (r.lo=q.lo ∧ r.hi=q.hi ∧ r.iz=q.iz ∧ r.iy=q.iy ∧ r.fee≤1000*q.fee))
    else TailMiddleRow.allTailRows.any (fun r=>decide (r.lo=q.lo ∧ r.hi=q.hi ∧ r.iz=q.iz ∧ r.iy=q.iy ∧ r.fee≤1000*q.fee)))=true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem mid_reflected_fee (G : GRH) {N : ℕ} (hN : 0<N) (he : Even N) (f : MidFee) (hf : f∈midFees)
    (c : Second.Rows.Cell N) (ha : (f.lo:ℝ)/128≤log N) (hb : log N≤(f.hi:ℝ)/128)
    (hZ : c.Z=(f.iz:ℝ)/128) (hY : c.Y=(f.iy:ℝ)/128) (hc : c.b=(f.hi:ℝ)/128)
    (hB : c.Bstar=((N:ℝ)/6)*Second.Rows.ActualDensity.activeSurvival N c.Z) :
    c.F₃≤(f.fee:ℝ)/10^9+(if f.hi≤67*128 then inactiveCredit N c.Z c.Y/2 else 0) := by
  rw [Second.Flow.activeSurvival_eq_V] at hB
  have hm:=List.all_eq_true.mp middle_exact_lookup f hf
  split at hm
  · obtain ⟨r,hr,hfit⟩:=List.any_eq_true.mp hm
    obtain ⟨hl,hh,hz,hy,hfee⟩:=of_decide_eq_true hfit
    have ⟨hg,hs⟩:=ExactMiddleRow.allMidRows_checked r hr
    have h:=r.reflected_row G MiddlePrefixHigh.allHigh_valid hg hs hN (even_iff_two_dvd.mp he) c
      (by simpa [hl] using ha) (by simpa [hh] using hb) (by simpa [hz] using hZ) (by simpa [hy] using hY) (by simpa [hh] using hc) hB
    rw [hh,←inactiveCredit_eq_mark hN] at h
    have hfee' : (r.fee:ℝ)≤1000*f.fee := by exact_mod_cast hfee
    have heq : (r.fee:ℝ)/middleScale≤(f.fee:ℝ)/10^9 := by norm_num [middleScale];linarith
    exact h.trans (add_le_add_left heq _)
  · obtain ⟨r,hr,hfit⟩:=List.any_eq_true.mp hm
    obtain ⟨hl,hh,hz,hy,hfee⟩:=of_decide_eq_true hfit
    have ⟨hg,hs⟩:=TailMiddleRow.allTailRows_checked r hr
    have h:=r.reflected_row G hg hs hN (even_iff_two_dvd.mp he) c
      (by simpa [hl] using ha) (by simpa [hh] using hb) (by simpa [hz] using hZ) (by simpa [hy] using hY) (by simpa [hh] using hc) hB
    have hcut : ¬f.hi≤67*128 := by have h0:=hg.1;have h1:=hg.2.1;omega
    rw [if_neg hcut,add_zero]
    have hfee' : (r.fee:ℝ)≤1000*f.fee := by exact_mod_cast hfee
    refine h.trans ?_
    norm_num [middleScale]
    linarith only [hfee']

end
end Second.Frames


