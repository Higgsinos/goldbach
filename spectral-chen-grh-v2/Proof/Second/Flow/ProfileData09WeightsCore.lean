import Second.Flow.PackedDotWide
import Second.Flow.PackedLiteral

namespace Second.Flow.Compact.Data09
open Finset Second.Early SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def commonEnd : ℕ := 3000

theorem commonTotalWide : tickTotal 2 commonEnd ≤ 8*S := by decide +kernel
theorem commonTotal : tickTotal 2 commonEnd < B := commonTotalWide.trans_lt (by decide)

end Second.Flow.Compact.Data09
