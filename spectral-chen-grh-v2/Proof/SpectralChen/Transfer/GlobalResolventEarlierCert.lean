import SpectralChen.Transfer.GlobalResolventEarlierOpening

namespace SpectralChen.Resolvent.Finite.Earlier
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem cert0 : certificate (groups 0) = true := by decide +kernel
theorem cert1 : certificate (groups 1) = true := by decide +kernel
theorem cert2 : certificate (groups 2) = true := by decide +kernel
theorem cert3 : certificate (groups 3) = true := by decide +kernel
theorem cert4 : certificate (groups 4) = true := by decide +kernel
theorem cert5 : certificate (groups 5) = true := by decide +kernel
theorem cert6 : certificate (groups 6) = true := by decide +kernel

theorem cert7 : certificate (groups 7) = true := by decide +kernel
theorem all_checked (i : ℕ) (hi : i < 8) : certificate (groups i) = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7


end SpectralChen.Resolvent.Finite.Earlier
#print axioms SpectralChen.Resolvent.Finite.Earlier.all_checked
