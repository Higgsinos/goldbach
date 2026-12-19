import SpectralChen.Transfer.GlobalResolventLowerCheck

namespace SpectralChen.Resolvent.Finite.Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
theorem cert0 : certificate (groups 0) (count 0) = true := by decide +kernel
theorem cert1 : certificate (groups 1) (count 1) = true := by decide +kernel
theorem cert2 : certificate (groups 2) (count 2) = true := by decide +kernel
theorem cert3 : certificate (groups 3) (count 3) = true := by decide +kernel
theorem cert4 : certificate (groups 4) (count 4) = true := by decide +kernel
theorem cert5 : certificate (groups 5) (count 5) = true := by decide +kernel
theorem cert6 : certificate (groups 6) (count 6) = true := by decide +kernel

theorem cert7 : certificate (groups 7) (count 7) = true := by decide +kernel
theorem cert8 : certificate (groups 8) (count 8) = true := by decide +kernel
theorem all_checked (i : ℕ) (hi : i < 9) : certificate (groups i) (count i) = true := by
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


end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.all_checked
