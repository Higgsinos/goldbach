import Chen.Intervals.S09.S09Cell
import Chen.Count.IntervalAssembly
import Chen.Intervals.S09.S09Test0
import Chen.Intervals.S09.S09Test1
import Chen.Intervals.S09.S09Test2
import Chen.Intervals.S09.S09Test3
import Chen.Intervals.S09.S09Test4
import Chen.Intervals.S09.S09Test5
import Chen.Intervals.S09.S09Test6
import Chen.Intervals.S09.S09Test7
import Chen.Intervals.S09.S09Test8
import Chen.Intervals.S09.S09Test9

/-! The interval [106,4600] and the analytic half-line have a common endpoint. -/
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent.Finite
open SignedReflection.Packets.Quantitative SignedReflection.Targets Real

theorem all_certificates (i : ℕ) (hi : i < 10) : Verify i = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9

theorem range (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (ha : 106 ≤ log N)
    (hb : log N ≤ 4600) : (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  obtain ⟨r,hr,hl,hu⟩ := cover ha hb
  exact complete G hr hn he hl hu (all_certificates _ (row_entry hr).1)

theorem s09 : RangeBound 106 4600 :=
  fun G N hn he ha hb => range G N hn he ha hb.le

theorem above106 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (h : 106 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases le_total (log N) 4600 with h'|h'
  · exact range G N hn he h h'
  · exact SignedReflection.Packets.HalfLine.common_bound G N he h'

#print axioms s09
#print axioms above106
end SignedReflection.Reciprocal.S09
