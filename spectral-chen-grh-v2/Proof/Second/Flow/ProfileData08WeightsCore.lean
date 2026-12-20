import Second.Flow.PackedDotWide
import Second.Flow.PackedLiteral

namespace Second.Flow.Compact.Data08
open Finset Second.Early SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def commonEnd : ℕ := 2084

theorem commonTotalWide : tickTotal 4 commonEnd ≤ 8*S := by decide +kernel
theorem commonTotal : tickTotal 4 commonEnd < B := commonTotalWide.trans_lt (by decide)

end Second.Flow.Compact.Data08
