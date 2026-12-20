import Second.Flow.AtomTable
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Atoms

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

private theorem a154 : AtomValid 154 (table 154) :=
  ⟨119, 123, 0x2c03, 2, by decide +kernel⟩

private theorem a155 : AtomValid 155 (table 155) :=
  ⟨123, 125, 0x5, 1, by decide +kernel⟩

private theorem a156 : AtomValid 156 (table 156) :=
  ⟨125, 129, 0x3, 2, by decide +kernel⟩

private theorem a157 : AtomValid 157 (table 157) :=
  ⟨129, 135, 0x1c05, 3, by decide +kernel⟩

private theorem a158 : AtomValid 158 (table 158) :=
  ⟨135, 139, 0x0, 2, by decide +kernel⟩

private theorem a159 : AtomValid 159 (table 159) :=
  ⟨139, 143, 0xc0b, 2, by decide +kernel⟩

private theorem a160 : AtomValid 160 (table 160) :=
  ⟨143, 147, 0x1407, 2, by decide +kernel⟩

private theorem a161 : AtomValid 161 (table 161) :=
  ⟨147, 153, 0x3, 3, by decide +kernel⟩

private theorem a162 : AtomValid 162 (table 162) :=
  ⟨153, 157, 0x1400, 2, by decide +kernel⟩

private theorem a163 : AtomValid 163 (table 163) :=
  ⟨157, 161, 0xc07, 2, by decide +kernel⟩

private theorem a164 : AtomValid 164 (table 164) :=
  ⟨161, 167, 0x2c00, 3, by decide +kernel⟩

private theorem a165 : AtomValid 165 (table 165) :=
  ⟨167, 173, 0xd00c00, 3, by decide +kernel⟩

private theorem a166 : AtomValid 166 (table 166) :=
  ⟨173, 179, 0x700c00, 3, by decide +kernel⟩

private theorem a167 : AtomValid 167 (table 167) :=
  ⟨179, 183, 0x3, 2, by decide +kernel⟩

private theorem a168 : AtomValid 168 (table 168) :=
  ⟨183, 189, 0x502c07, 3, by decide +kernel⟩

private theorem a169 : AtomValid 169 (table 169) :=
  ⟨189, 195, 0xd, 3, by decide +kernel⟩

theorem cert154to169 (j : Nat) (hlo : 154 ≤ j) (hhi : j ≤ 169) : AtomValid j (table j) := by
  interval_cases j
  · exact a154
  · exact a155
  · exact a156
  · exact a157
  · exact a158
  · exact a159
  · exact a160
  · exact a161
  · exact a162
  · exact a163
  · exact a164
  · exact a165
  · exact a166
  · exact a167
  · exact a168
  · exact a169

end Second.Flow.Atoms
