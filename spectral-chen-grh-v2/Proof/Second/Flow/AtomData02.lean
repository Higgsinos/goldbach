import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a186 : AtomValid 186 (table 186) :=
  ⟨323, 333, 0xd00c0700003, 5, by decide +kernel⟩

private theorem a187 : AtomValid 187 (table 187) :=
  ⟨333, 345, 0x140000c0b01c05, 6, by decide +kernel⟩

private theorem a188 : AtomValid 188 (table 188) :=
  ⟨345, 355, 0xd00005, 5, by decide +kernel⟩

private theorem a189 : AtomValid 189 (table 189) :=
  ⟨355, 367, 0x440004c0b01400, 6, by decide +kernel⟩

private theorem a190 : AtomValid 190 (table 190) :=
  ⟨367, 377, 0x301c000140d, 5, by decide +kernel⟩

private theorem a191 : AtomValid 191 (table 191) :=
  ⟨377, 391, 0xc0002c0300011, 7, by decide +kernel⟩

private theorem a192 : AtomValid 192 (table 192) :=
  ⟨391, 403, 0xc05000130000d, 6, by decide +kernel⟩

private theorem a193 : AtomValid 193 (table 193) :=
  ⟨403, 415, 0x140b0000301c05, 6, by decide +kernel⟩

private theorem a194 : AtomValid 194 (table 194) :=
  ⟨415, 429, 0x30000000c1101c0d, 7, by decide +kernel⟩

private theorem a195 : AtomValid 195 (table 195) :=
  ⟨429, 443, 0x504c0001c00, 7, by decide +kernel⟩

private theorem a196 : AtomValid 196 (table 196) :=
  ⟨443, 457, 0x500c0002c0303400, 7, by decide +kernel⟩

private theorem a197 : AtomValid 197 (table 197) :=
  ⟨457, 471, 0x11000000140001c03, 7, by decide +kernel⟩

private theorem a198 : AtomValid 198 (table 198) :=
  ⟨471, 485, 0xb04c030000d01c05, 7, by decide +kernel⟩

private theorem a199 : AtomValid 199 (table 199) :=
  ⟨485, 501, 0x30001102c0700003, 8, by decide +kernel⟩

private theorem a200 : AtomValid 200 (table 200) :=
  ⟨501, 517, 0x50340001c130140b, 8, by decide +kernel⟩

private theorem a201 : AtomValid 201 (table 201) :=
  ⟨517, 533, 0xc00000070441700c0d, 8, by decide +kernel⟩

theorem cert186to201 (j : Nat) (hlo : 186 ≤ j) (hhi : j ≤ 201) : AtomValid j (table j) := by
  interval_cases j
  · exact a186
  · exact a187
  · exact a188
  · exact a189
  · exact a190
  · exact a191
  · exact a192
  · exact a193
  · exact a194
  · exact a195
  · exact a196
  · exact a197
  · exact a198
  · exact a199
  · exact a200
  · exact a201

end Second.Flow.Atoms
