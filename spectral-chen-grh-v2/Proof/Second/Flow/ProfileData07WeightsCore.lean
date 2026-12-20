import Second.Flow.PackedDotWide
import Second.Flow.PackedLiteral

namespace Second.Flow.Compact.Data07
open Finset Second.Early SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def commonEnd : ℕ := 2348

theorem commonTotalWide : tickTotal 8 commonEnd ≤ 8*S := by decide +kernel
theorem commonTotal : tickTotal 8 commonEnd < B := commonTotalWide.trans_lt (by decide)

end Second.Flow.Compact.Data07
