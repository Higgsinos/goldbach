import Second.Frames.CompactNumeric

/-! Directed compact reflected prices, checked by exact arithmetic. -/
namespace Second.Frames.CompactPrincipal
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def numericData40 : List NumericRow := [
  ⟨1139200,1152000,109056,375808,2198764500,1,1,194021150920,206931108,1315070134125783,5866243481493665⟩,
  ⟨1152000,1164800,110592,379904,2223731351,1,1,193831660445,207048795,1312201796658809,5854790560587036⟩,
  ⟨1164800,1177600,111616,384000,2248698564,1,1,193987937713,207232518,1315949341153561,5864235245929479⟩
]

theorem numericData40_checked : numericData40.all (fun r=>decide r.good)=true := by decide +kernel

end Second.Frames.CompactPrincipal
