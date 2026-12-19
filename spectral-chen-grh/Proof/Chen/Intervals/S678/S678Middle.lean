import Chen.Intervals.S678.S678Run
namespace SignedReflection.Reciprocal.Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem middle0 : validAt true 0 = true := by decide +kernel
theorem middle1 : validAt true 1 = true := by decide +kernel
theorem middle2 : validAt true 2 = true := by decide +kernel
theorem middle3 : validAt true 3 = true := by decide +kernel
theorem middle4 : validAt true 4 = true := by decide +kernel
theorem middle5 : validAt true 5 = true := by decide +kernel
theorem middle6 : validAt true 6 = true := by decide +kernel

theorem middle_complete (i : ℕ) (hi : i < 7) : validAt true i = true := by
  interval_cases i
  · exact middle0
  · exact middle1
  · exact middle2
  · exact middle3
  · exact middle4
  · exact middle5
  · exact middle6

#print axioms middle_complete
end SignedReflection.Reciprocal.Lower
