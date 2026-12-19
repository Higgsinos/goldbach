import Chen.Intervals.S09.S09Run

namespace SignedReflection.Reciprocal.S09
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

theorem cert0 : Verify 0 = true := by decide +kernel
#print axioms cert0
end SignedReflection.Reciprocal.S09
