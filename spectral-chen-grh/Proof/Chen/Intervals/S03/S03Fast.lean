import Chen.Intervals.S03.S03Run
import SpectralChen.Samples.GlobalFineCache

namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes

def rapid (r : Row) :=
  let a := Fine.earlyPr r.X r.k r.i r.j
  let b := Fine.earlySq r.X r.k r.R r.i r.j
  let c := 10*r.D*S + 5*(a+b) + r.R*(360*r.root+11*r.tail)
  r.shape && r.plain.check && r.tagged.check &&
    decide (1000*(c*10000000000 + 10*r.m*S^2) ≤ 999*10*10000000000*S^2)

theorem rapid_paid (r : Row) (hr : r.rapid = true) : r.paid = true := by
  unfold rapid at hr
  simp only [Bool.and_eq_true] at hr
  have hh := hr.1.1.1
  unfold shape at hh
  have hi : 96 ≤ r.i := by
    have hz := (of_decide_eq_true hh).2.2.1
    unfold i; omega
  rw [Fine.cache_pr _ _ _ _ hi,Fine.cache_sq _ _ _ _ _ hi] at hr
  unfold paid
  simp only [Bool.and_eq_true]
  exact hr

end SignedReflection.Reciprocal.Micro.Row
