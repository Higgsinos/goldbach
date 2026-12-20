import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a218 : AtomValid 218 (table 218) :=
  ⟨881, 909, 0x50000702c13014170741101c0500003, 14, by decide +kernel⟩

private theorem a219 : AtomValid 219 (table 219) :=
  ⟨909, 937, 0xb01407000030340500c0004c0304400, 14, by decide +kernel⟩

private theorem a220 : AtomValid 220 (table 220) :=
  ⟨937, 967, 0x30001701c0003403000050740707c0301400, 15, by decide +kernel⟩

private theorem a221 : AtomValid 221 (table 221) :=
  ⟨967, 997, 0x13000070340002c030000501c170000301400, 15, by decide +kernel⟩

private theorem a222 : AtomValid 222 (table 222) :=
  ⟨997, 1029, 0xc0d0440504c0000c00074030000007c0503407, 16, by decide +kernel⟩

private theorem a223 : AtomValid 223 (table 223) :=
  ⟨1029, 1061, 0x5c110000301c1300c000000d0140700c00, 16, by decide +kernel⟩

private theorem a224 : AtomValid 224 (table 224) :=
  ⟨1061, 1095, 0x140b000110740500c0d05c1307c0002c0000005, 17, by decide +kernel⟩

private theorem a225 : AtomValid 225 (table 225) :=
  ⟨1095, 1131, 0x700c00044030000b01c050000304c00014170001d, 18, by decide +kernel⟩

private theorem a226 : AtomValid 226 (table 226) :=
  ⟨1131, 1167, 0x2c0500c1101c030141f00c000000b0341300c0001403, 18, by decide +kernel⟩

private theorem a227 : AtomValid 227 (table 227) :=
  ⟨1167, 1203, 0x1c0005c0502c030000d01400074030000504c0b00003, 18, by decide +kernel⟩

private theorem a228 : AtomValid 228 (table 228) :=
  ⟨1203, 1241, 0x50441f01c000140005c0b0000700c000000304c0001c11, 19, by decide +kernel⟩

private theorem a229 : AtomValid 229 (table 229) :=
  ⟨1241, 1281, 0x2c050740000c07014030000d00c1701c0307c130440000007, 20, by decide +kernel⟩

private theorem a230 : AtomValid 230 (table 230) :=
  ⟨1281, 1321, 0x5034000000301c0000c000001d0001105c0d0140300000, 20, by decide +kernel⟩

private theorem a231 : AtomValid 231 (table 231) :=
  ⟨1321, 1363, 0x70140000c0b07c0501c0d00c110140304c0702c0505c030001d, 21, by decide +kernel⟩

private theorem a232 : AtomValid 232 (table 232) :=
  ⟨1363, 1407, 0x3400094030000b04407000030141300c0d01c1f02c0000c1701407, 22, by decide +kernel⟩

private theorem a233 : AtomValid 233 (table 233) :=
  ⟨1407, 1451, 0x1100c050340b0740004c00000030000700c0002c250440005c00, 22, by decide +kernel⟩

theorem cert218to233 (j : Nat) (hlo : 218 ≤ j) (hhi : j ≤ 233) : AtomValid j (table j) := by
  interval_cases j
  · exact a218
  · exact a219
  · exact a220
  · exact a221
  · exact a222
  · exact a223
  · exact a224
  · exact a225
  · exact a226
  · exact a227
  · exact a228
  · exact a229
  · exact a230
  · exact a231
  · exact a232
  · exact a233

end Second.Flow.Atoms
