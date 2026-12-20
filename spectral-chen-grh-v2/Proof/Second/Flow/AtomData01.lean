import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a170 : AtomValid 170 (table 170) :=
  ⟨195, 201, 0x3, 3, by decide +kernel⟩

private theorem a171 : AtomValid 171 (table 171) :=
  ⟨201, 209, 0x1c0500c0b, 4, by decide +kernel⟩

private theorem a172 : AtomValid 172 (table 172) :=
  ⟨209, 215, 0xc05, 3, by decide +kernel⟩

private theorem a173 : AtomValid 173 (table 173) :=
  ⟨215, 221, 0x700c0d, 3, by decide +kernel⟩

private theorem a174 : AtomValid 174 (table 174) :=
  ⟨221, 229, 0x500000, 4, by decide +kernel⟩

private theorem a175 : AtomValid 175 (table 175) :=
  ⟨229, 237, 0x2c0001403, 4, by decide +kernel⟩

private theorem a176 : AtomValid 176 (table 176) :=
  ⟨237, 243, 0x3, 3, by decide +kernel⟩

private theorem a177 : AtomValid 177 (table 177) :=
  ⟨243, 251, 0x1c0d00c00, 4, by decide +kernel⟩

private theorem a178 : AtomValid 178 (table 178) :=
  ⟨251, 259, 0x2c0500007, 4, by decide +kernel⟩

private theorem a179 : AtomValid 179 (table 179) :=
  ⟨259, 267, 0xc0001403, 4, by decide +kernel⟩

private theorem a180 : AtomValid 180 (table 180) :=
  ⟨267, 277, 0xd02c00, 5, by decide +kernel⟩

private theorem a181 : AtomValid 181 (table 181) :=
  ⟨277, 285, 0xc0000005, 4, by decide +kernel⟩

private theorem a182 : AtomValid 182 (table 182) :=
  ⟨285, 295, 0x70440300005, 5, by decide +kernel⟩

private theorem a183 : AtomValid 183 (table 183) :=
  ⟨295, 303, 0x2c0d01c03, 4, by decide +kernel⟩

private theorem a184 : AtomValid 184 (table 184) :=
  ⟨303, 313, 0x50000300000, 5, by decide +kernel⟩

private theorem a185 : AtomValid 185 (table 185) :=
  ⟨313, 323, 0x70000b00c11, 5, by decide +kernel⟩

theorem cert170to185 (j : Nat) (hlo : 170 ≤ j) (hhi : j ≤ 185) : AtomValid j (table j) := by
  interval_cases j
  · exact a170
  · exact a171
  · exact a172
  · exact a173
  · exact a174
  · exact a175
  · exact a176
  · exact a177
  · exact a178
  · exact a179
  · exact a180
  · exact a181
  · exact a182
  · exact a183
  · exact a184
  · exact a185

end Second.Flow.Atoms
