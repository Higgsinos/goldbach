import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a202 : AtomValid 202 (table 202) :=
  ⟨533, 551, 0x500c0b000030140000c13, 9, by decide +kernel⟩

private theorem a203 : AtomValid 203 (table 203) :=
  ⟨551, 567, 0x1c050000d0440001407, 8, by decide +kernel⟩

private theorem a204 : AtomValid 204 (table 204) :=
  ⟨567, 585, 0x305c0000c0702c0d, 9, by decide +kernel⟩

private theorem a205 : AtomValid 205 (table 205) :=
  ⟨585, 605, 0x1300c00044030000000c0b, 10, by decide +kernel⟩

private theorem a206 : AtomValid 206 (table 206) :=
  ⟨605, 623, 0x1c0d000050000005c07, 9, by decide +kernel⟩

private theorem a207 : AtomValid 207 (table 207) :=
  ⟨623, 643, 0x14130440000c050340300000, 10, by decide +kernel⟩

private theorem a208 : AtomValid 208 (table 208) :=
  ⟨643, 665, 0x50000b01c00014030000004413, 11, by decide +kernel⟩

private theorem a209 : AtomValid 209 (table 209) :=
  ⟨665, 685, 0x5c0302c000140001c0300005, 10, by decide +kernel⟩

private theorem a210 : AtomValid 210 (table 210) :=
  ⟨685, 707, 0x30340002c05044030001301407, 11, by decide +kernel⟩

private theorem a211 : AtomValid 211 (table 211) :=
  ⟨707, 729, 0xc17034030000700c0500003, 11, by decide +kernel⟩

private theorem a212 : AtomValid 212 (table 212) :=
  ⟨729, 753, 0x440001c0b000130000500c0700003, 12, by decide +kernel⟩

private theorem a213 : AtomValid 213 (table 213) :=
  ⟨753, 777, 0x140005c0001c110340000c0001407, 12, by decide +kernel⟩

private theorem a214 : AtomValid 214 (table 214) :=
  ⟨777, 801, 0x4c0b00c050000301c0d0140004403, 12, by decide +kernel⟩

private theorem a215 : AtomValid 215 (table 215) :=
  ⟨801, 827, 0xb05c030000000c0504c0d0000002c00, 13, by decide +kernel⟩

private theorem a216 : AtomValid 216 (table 216) :=
  ⟨827, 853, 0xc11014030001d00c0d02c0305c00, 13, by decide +kernel⟩

private theorem a217 : AtomValid 217 (table 217) :=
  ⟨853, 881, 0x4c0000007000050440b0340301c0000c00, 14, by decide +kernel⟩

theorem cert202to217 (j : Nat) (hlo : 202 ≤ j) (hhi : j ≤ 217) : AtomValid j (table j) := by
  interval_cases j
  · exact a202
  · exact a203
  · exact a204
  · exact a205
  · exact a206
  · exact a207
  · exact a208
  · exact a209
  · exact a210
  · exact a211
  · exact a212
  · exact a213
  · exact a214
  · exact a215
  · exact a216
  · exact a217

end Second.Flow.Atoms
