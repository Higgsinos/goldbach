import Second.Early.VeryShortCertified
import Second.Early.MicroCoverage
import Second.Early.FortyCertified
import Second.Early.LowCoverage
import Second.Combine

/-! The three lower spectral families overlap at their certified
rational endpoints. The first finite interval below fourteen is the
independent binary certificate. -/
noncomputable section
namespace Second
open Real SignedReflection SignedReflection.Targets

/-- Subdivide the lower spectral range, with the late reflected estimate
and the finite spectral checks supplied at their native cells. -/
theorem short_spectral_of_prices (G : GRH)
    (hcheck03 : ∀ g∈Early.groups03,g.checked=true)
    (hrefLate : ∀ (N : ℕ) (g : Early.Group03) (row : Early.Row03)
      (hg : g∈Early.groups03) (hr : row∈g.rows) (hN : 0<N) (he : Even N)
      (hl : (row.lo:ℝ)/400≤log N) (hu : log N<(row.hi:ℝ)/400),
      11650≤row.lo → (Early.actualCell03 N g row hg hr hN hl hu).F₃≤(row.reflection:ℝ)/10^10)
    (href45 : ∀ (N : ℕ) (g : Early.Group45) (row : Early.Row45)
      (hg : g∈Early.groups45) (hr : row∈g.rows) (hN : 0<N) (he : Even N)
      (hl : (row.lo:ℝ)/128≤log N) (hu : log N<(row.hi:ℝ)/128),
      let c := Early.actualCell45 N g row hg hr hN hl hu
      c.F₃≤(row.reflection:ℝ)/10^12+0.0025+Early.inactiveMark N c.Z c.Y/2)
    {N : ℕ} (hN : 0<N) (he : Even N) (hl : 14≤log N) (hu : log N<56) :
    0<Rj N 1+Rj N 2 := by
  by_cases h21 : log N<21
  · exact Early.very_short_range_of_checked G Early.checked02 (Early.low02_reflected_fee G) hN he hl h21
  by_cases h45 : log N<(5411:ℝ)/128
  · apply Early.micro_range_of_checked G hcheck03 _ hN he (le_of_not_gt h21) (by linarith)
    intro n g row hg hr hn he ha hb
    by_cases hs : row.lo<11650
    · exact Early.low03_reflected_fee G n g row hg hr hn he ha hb hs
    · exact hrefLate n g row hg hr hn he ha hb (le_of_not_gt hs)
  exact Early.forty_range_of_checked G Early.checked45 href45 hN he (le_of_not_gt h45) hu

end Second

