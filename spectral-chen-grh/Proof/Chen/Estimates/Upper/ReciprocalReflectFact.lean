import Chen.Estimates.Upper.ReciprocalReflect
import Chen.Intervals.S09.S09Budget

noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B tripleWeight)
open Real Targets

theorem reflected (G : GRH) {r : Row} (hr : r ∈ rows) {N : ℕ} (hn : 4 ≤ N)
    (hl : r.lo/128 ≤ log N) (hu : log N ≤ r.hi/128)
    (f : Fact r (s09Group (groupIndex r))) :
    let z := s09Group (groupIndex r)
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      1.001*0.743/0.738*val r.m*(r.iz/128)/((r.refl z:ℝ)*(1/z.K))*(1+val (r.tr z)) + 1/10^9 := by
  obtain ⟨hi,e⟩ := row_entry hr
  apply row_reflected G hr e (OpeningGroup.all_valid _ hi) (OpeningGroup.all_checked _ hi)
    (group_dvd hi) f.product _ f.last hn hl hu
  unfold Row.indices
  exact decide_eq_true ⟨f.low,f.high,f.band,f.top,f.fits,f.anchor,f.positive,f.cover⟩

end SignedReflection.Reciprocal.S09
#print axioms SignedReflection.Reciprocal.S09.reflected
