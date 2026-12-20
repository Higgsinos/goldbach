import Second.Early.PackedFast

namespace Second.Early
open SpectralChen.Lanes
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem fast64_checked : testPower 1361 1135047113432355402 fast64Literal=true := by decide +kernel
theorem fast32_checked : testPower 897 1117449839007427529 fast32Literal=true := by decide +kernel

end Second.Early
