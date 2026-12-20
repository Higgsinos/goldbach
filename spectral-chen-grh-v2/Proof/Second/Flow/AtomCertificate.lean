import Second.Flow.AtomData00
import Second.Flow.AtomData01
import Second.Flow.AtomData02
import Second.Flow.AtomData03
import Second.Flow.AtomData04
import Second.Flow.AtomData05
import Second.Flow.AtomData06
import Second.Flow.AtomData07
import Second.Flow.AtomData08
import Second.Flow.AtomData09
import Second.Flow.AtomData10
import Second.Flow.AtomData11
import Second.Flow.AtomData12
import Second.Flow.AtomData13
import Second.Flow.AtomData14
import Second.Flow.AtomData15
import Second.Flow.AtomData16

namespace Second.Flow.Atoms

theorem weighted_certificate (j : Nat) (hlo : 154 ≤ j) (hhi : j ≤ 416) : AtomValid j (table j) := by
  by_cases h21 : j ≤ 169
  · exact cert154to169 j (by omega) h21
  by_cases h23 : j ≤ 185
  · exact cert170to185 j (by omega) h23
  by_cases h25 : j ≤ 201
  · exact cert186to201 j (by omega) h25
  by_cases h27 : j ≤ 217
  · exact cert202to217 j (by omega) h27
  by_cases h29 : j ≤ 233
  · exact cert218to233 j (by omega) h29
  by_cases h31 : j ≤ 249
  · exact cert234to249 j (by omega) h31
  by_cases h33 : j ≤ 265
  · exact cert250to265 j (by omega) h33
  by_cases h35 : j ≤ 281
  · exact cert266to281 j (by omega) h35
  by_cases h37 : j ≤ 297
  · exact cert282to297 j (by omega) h37
  by_cases h39 : j ≤ 313
  · exact cert298to313 j (by omega) h39
  by_cases h41 : j ≤ 329
  · exact cert314to329 j (by omega) h41
  by_cases h43 : j ≤ 345
  · exact cert330to345 j (by omega) h43
  by_cases h45 : j ≤ 361
  · exact cert346to361 j (by omega) h45
  by_cases h47 : j ≤ 377
  · exact cert362to377 j (by omega) h47
  by_cases h49 : j ≤ 393
  · exact cert378to393 j (by omega) h49
  by_cases h51 : j ≤ 409
  · exact cert394to409 j (by omega) h51
  exact cert410to416 j (by omega) hhi

end Second.Flow.Atoms
