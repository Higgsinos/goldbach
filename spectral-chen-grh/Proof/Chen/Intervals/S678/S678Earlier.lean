import Chen.Intervals.S678.S678Run
namespace SignedReflection.Reciprocal.Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem earlier0 : validAt false 0 = true := by decide +kernel
theorem earlier1 : validAt false 1 = true := by decide +kernel
theorem earlier2 : validAt false 2 = true := by decide +kernel
theorem earlier3 : validAt false 3 = true := by decide +kernel
theorem earlier4 : validAt false 4 = true := by decide +kernel
theorem earlier5 : validAt false 5 = true := by decide +kernel
theorem earlier6 : validAt false 6 = true := by decide +kernel
theorem earlier7 : validAt false 7 = true := by decide +kernel

theorem earlier_complete (i : ℕ) (hi : i < 8) : validAt false i = true := by
  interval_cases i
  · exact earlier0
  · exact earlier1
  · exact earlier2
  · exact earlier3
  · exact earlier4
  · exact earlier5
  · exact earlier6
  · exact earlier7

#print axioms earlier_complete
end SignedReflection.Reciprocal.Lower
