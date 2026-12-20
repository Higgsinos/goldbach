import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a234 : AtomValid 234 (table 234) :=
  ⟨1451, 1497, 0x141f0000304c0500c0d0000301407074000000b0000001c0005c03, 23, by decide +kernel⟩

private theorem a235 : AtomValid 235 (table 235) :=
  ⟨1497, 1545, 0x1300c0702c03000110142507c0d0000500c0b000070141d04c1700005, 24, by decide +kernel⟩

private theorem a236 : AtomValid 236 (table 236) :=
  ⟨1545, 1595, 0x110000b0000500c0001c030140000c000340704c0007c000141701c2500c1d, 25, by decide +kernel⟩

private theorem a237 : AtomValid 237 (table 237) :=
  ⟨1595, 1645, 0x340001c050000000c0004c0b0000000c0d0000301c170140002c0307c07, 25, by decide +kernel⟩

private theorem a238 : AtomValid 238 (table 238) :=
  ⟨1645, 1697, 0xc110341d0140001c0b000250000000c070140d05c290440501c0304c0001400, 26, by decide +kernel⟩

private theorem a239 : AtomValid 239 (table 239) :=
  ⟨1697, 1751, 0x1c0d07c030001d00c07044030000005c0b04c030000500c25000070140002c11, 27, by decide +kernel⟩

private theorem a240 : AtomValid 240 (table 240) :=
  ⟨1751, 1807, 0xd01c0000c290141f0741700c050000303400044000000302c0500c070000304c0d, 28, by decide +kernel⟩

private theorem a241 : AtomValid 241 (table 241) :=
  ⟨1807, 1865, 0x30002502c1704403000050741f0000d0140b00c0704c290002b00c1101c030340005c05, 29, by decide +kernel⟩

private theorem a242 : AtomValid 242 (table 242) :=
  ⟨1865, 1923, 0x1c00000050000004c07074250001f00c0501c030000b0140005c0d0000500c1304403, 29, by decide +kernel⟩

private theorem a243 : AtomValid 243 (table 243) :=
  ⟨1923, 1985, 0xb0a403000000ac0d01c030740502c000001f05c1300c250340501c0b00c00014030000700c05, 31, by decide +kernel⟩

private theorem a244 : AtomValid 244 (table 244) :=
  ⟨1985, 2047, 0x440b000130000007400014030a40002c1f000030ac11014000000304c2501c000340301417, 31, by decide +kernel⟩

private theorem a245 : AtomValid 245 (table 245) :=
  ⟨2047, 2113, 0x301c000141107403000070340004c030141f02c0000005000000a417014030000b00c050ac2500000, 33, by decide +kernel⟩

private theorem a246 : AtomValid 246 (table 246) :=
  ⟨2113, 2179, 0x50740d01c0b044030000000c070001f000000341301c030000500c11000070140b00c0d0a41d01c00, 33, by decide +kernel⟩

private theorem a247 : AtomValid 247 (table 247) :=
  ⟨2179, 2249, 0x30941700c0b01c2b0140d00c1f000070002f02c000140301c0004c050440305c1d01400000030000501c0d, 35, by decide +kernel⟩

private theorem a248 : AtomValid 248 (table 248) :=
  ⟨2249, 2321, 0x30a42500c1307c050000000c00034170ac0000c0500007074000440004c0d0bc0500c00000030140700c0b, 36, by decide +kernel⟩

private theorem a249 : AtomValid 249 (table 249) :=
  ⟨2321, 2395, 0x1707c0d04425000050a4000000b01c0007400034050000700c110ac0305c0001c130000d000000141f0000300005, 37, by decide +kernel⟩

theorem cert234to249 (j : Nat) (hlo : 234 ≤ j) (hhi : j ≤ 249) : AtomValid j (table j) := by
  interval_cases j
  · exact a234
  · exact a235
  · exact a236
  · exact a237
  · exact a238
  · exact a239
  · exact a240
  · exact a241
  · exact a242
  · exact a243
  · exact a244
  · exact a245
  · exact a246
  · exact a247
  · exact a248
  · exact a249

end Second.Flow.Atoms
