import Chen.Intervals.S45.S45Run
namespace SignedReflection.Reciprocal.Tiny
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem cert0 : validAt 0 = true := by decide +kernel
theorem cert1 : validAt 1 = true := by decide +kernel
theorem cert2 : validAt 2 = true := by decide +kernel
theorem cert3 : validAt 3 = true := by decide +kernel
theorem cert4 : validAt 4 = true := by decide +kernel
theorem cert5 : validAt 5 = true := by decide +kernel
theorem cert6 : validAt 6 = true := by decide +kernel
theorem cert7 : validAt 7 = true := by decide +kernel
theorem cert8 : validAt 8 = true := by decide +kernel

theorem replayed (i : ℕ) (hi : i < 9) : validAt i = true := by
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

#print axioms replayed
end SignedReflection.Reciprocal.Tiny
