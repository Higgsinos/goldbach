import Second.Frames.TraceLogMoment

/-! The finite small-prime constants used by the compact character frame.
Each integer root and logarithmic digit is certified by an exact power
inequality. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxRecDepth 4096

def compactPrimes : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293}

def rootFloor : ℕ → ℕ
  | 7 => 2
  | 11 => 3
  | 13 => 3
  | 17 => 4
  | 19 => 4
  | 23 => 4
  | 29 => 5
  | 31 => 5
  | 37 => 6
  | 41 => 6
  | 43 => 6
  | 47 => 6
  | 53 => 7
  | 59 => 7
  | 61 => 7
  | 67 => 8
  | 71 => 8
  | 73 => 8
  | 79 => 8
  | 83 => 9
  | 89 => 9
  | 97 => 9
  | 101 => 10
  | 103 => 10
  | 107 => 10
  | 109 => 10
  | 113 => 10
  | 127 => 11
  | 131 => 11
  | 137 => 11
  | 139 => 11
  | 149 => 12
  | 151 => 12
  | 157 => 12
  | 163 => 12
  | 167 => 12
  | 173 => 13
  | 179 => 13
  | 181 => 13
  | 191 => 13
  | 193 => 13
  | 197 => 14
  | 199 => 14
  | 211 => 14
  | 223 => 14
  | 227 => 15
  | 229 => 15
  | 233 => 15
  | 239 => 15
  | 241 => 15
  | 251 => 15
  | 257 => 16
  | 263 => 16
  | 269 => 16
  | 271 => 16
  | 277 => 16
  | 281 => 16
  | 283 => 16
  | 293 => 17
  | _ => 1

def logDigit : ℕ → ℕ
  | 7 => 23
  | 11 => 28
  | 13 => 30
  | 17 => 33
  | 19 => 34
  | 23 => 37
  | 29 => 39
  | 31 => 40
  | 37 => 42
  | 41 => 43
  | 43 => 44
  | 47 => 45
  | 53 => 46
  | 59 => 48
  | 61 => 48
  | 67 => 49
  | 71 => 50
  | 73 => 50
  | 79 => 51
  | 83 => 52
  | 89 => 52
  | 97 => 53
  | 101 => 54
  | 103 => 54
  | 107 => 54
  | 109 => 55
  | 113 => 55
  | 127 => 56
  | 131 => 57
  | 137 => 57
  | 139 => 57
  | 149 => 58
  | 151 => 58
  | 157 => 59
  | 163 => 59
  | 167 => 60
  | 173 => 60
  | 179 => 60
  | 181 => 60
  | 191 => 61
  | 193 => 61
  | 197 => 61
  | 199 => 62
  | 211 => 62
  | 223 => 63
  | 227 => 63
  | 229 => 63
  | 233 => 63
  | 239 => 64
  | 241 => 64
  | 251 => 64
  | 257 => 65
  | 263 => 65
  | 269 => 65
  | 271 => 65
  | 277 => 65
  | 281 => 66
  | 283 => 66
  | 293 => 66
  | _ => 1

set_option maxHeartbeats 1000000 in
theorem compact_coords {p : ℕ} (hp : p∈compactPrimes) :
    7≤p ∧ 0<rootFloor p ∧ (rootFloor p)^2≤p ∧ p^8≤2^(logDigit p) := by
  simp only [compactPrimes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [rootFloor,logDigit]

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_0 {p : ℕ} (hl : 7≤p) (hu : p≤36) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠8 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠9 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠10 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠12 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠14 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠15 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠16 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠18 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠20 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠21 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠22 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠24 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠25 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠26 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠27 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠28 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠30 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠32 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠33 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠34 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠35 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠36 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_1 {p : ℕ} (hl : 37≤p) (hu : p≤66) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠38 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠39 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠40 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠42 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠44 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠45 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠46 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠48 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠49 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠50 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠51 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠52 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠54 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠55 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠56 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠57 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠58 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠60 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠62 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠63 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠64 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠65 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠66 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_2 {p : ℕ} (hl : 67≤p) (hu : p≤96) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠68 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠69 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠70 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠72 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠74 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠75 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠76 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠77 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠78 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠80 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠81 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠82 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠84 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠85 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠86 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠87 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠88 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠90 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠91 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠92 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠93 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠94 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠95 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠96 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_3 {p : ℕ} (hl : 97≤p) (hu : p≤126) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠98 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠99 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠100 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠102 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠104 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠105 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠106 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠108 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠110 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠111 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠112 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠114 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠115 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠116 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠117 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠118 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠119 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠120 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (11:ℕ)≠121 by decide) ((hp.eq_one_or_self_of_dvd 11 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠122 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠123 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠124 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠125 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠126 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_4 {p : ℕ} (hl : 127≤p) (hu : p≤156) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠128 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠129 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠130 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠132 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠133 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠134 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠135 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠136 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠138 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠140 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠141 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠142 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (11:ℕ)≠143 by decide) ((hp.eq_one_or_self_of_dvd 11 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠144 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠145 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠146 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠147 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠148 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠150 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠152 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠153 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠154 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠155 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠156 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_5 {p : ℕ} (hl : 157≤p) (hu : p≤186) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠158 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠159 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠160 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠161 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠162 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠164 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠165 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠166 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠168 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (13:ℕ)≠169 by decide) ((hp.eq_one_or_self_of_dvd 13 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠170 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠171 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠172 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠174 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠175 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠176 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠177 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠178 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠180 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠182 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠183 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠184 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠185 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠186 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_6 {p : ℕ} (hl : 187≤p) (hu : p≤216) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · exact False.elim ((show (11:ℕ)≠187 by decide) ((hp.eq_one_or_self_of_dvd 11 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠188 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠189 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠190 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠192 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠194 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠195 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠196 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠198 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠200 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠201 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠202 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠203 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠204 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠205 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠206 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠207 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠208 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (11:ℕ)≠209 by decide) ((hp.eq_one_or_self_of_dvd 11 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠210 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠212 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠213 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠214 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠215 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠216 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_7 {p : ℕ} (hl : 217≤p) (hu : p≤246) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · exact False.elim ((show (7:ℕ)≠217 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠218 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠219 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠220 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (13:ℕ)≠221 by decide) ((hp.eq_one_or_self_of_dvd 13 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠222 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠224 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠225 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠226 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠228 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠230 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠231 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠232 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠234 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠235 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠236 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠237 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠238 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠240 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠242 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠243 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠244 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠245 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠246 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_8 {p : ℕ} (hl : 247≤p) (hu : p≤276) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · exact False.elim ((show (13:ℕ)≠247 by decide) ((hp.eq_one_or_self_of_dvd 13 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠248 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠249 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠250 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠252 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (11:ℕ)≠253 by decide) ((hp.eq_one_or_self_of_dvd 11 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠254 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠255 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠256 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠258 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠259 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠260 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠261 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠262 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠264 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠265 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠266 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠267 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠268 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠270 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠272 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠273 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠274 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠275 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠276 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))

set_option maxHeartbeats 1000000 in
private theorem compact_coverage_9 {p : ℕ} (hl : 277≤p) (hu : p≤299) (hp : p.Prime) : p∈compactPrimes := by
  interval_cases p
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠278 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠279 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠280 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠282 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠284 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠285 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠286 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (7:ℕ)≠287 by decide) ((hp.eq_one_or_self_of_dvd 7 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠288 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (17:ℕ)≠289 by decide) ((hp.eq_one_or_self_of_dvd 17 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠290 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠291 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠292 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · simp [compactPrimes]
  · exact False.elim ((show (2:ℕ)≠294 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (5:ℕ)≠295 by decide) ((hp.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠296 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (3:ℕ)≠297 by decide) ((hp.eq_one_or_self_of_dvd 3 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (2:ℕ)≠298 by decide) ((hp.eq_one_or_self_of_dvd 2 (by decide)).resolve_left (by decide)))
  · exact False.elim ((show (13:ℕ)≠299 by decide) ((hp.eq_one_or_self_of_dvd 13 (by decide)).resolve_left (by decide)))

theorem compact_coverage {p : ℕ} (h7 : 7≤p) (h300 : p<300) (hp : p.Prime) : p∈compactPrimes := by
  have hh : (7≤p ∧ p≤36) ∨ (37≤p ∧ p≤66) ∨ (67≤p ∧ p≤96) ∨ (97≤p ∧ p≤126) ∨ (127≤p ∧ p≤156) ∨ (157≤p ∧ p≤186) ∨ (187≤p ∧ p≤216) ∨ (217≤p ∧ p≤246) ∨ (247≤p ∧ p≤276) ∨ (277≤p ∧ p≤299) := by omega
  rcases hh with ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact compact_coverage_0 hl hu hp
  · exact compact_coverage_1 hl hu hp
  · exact compact_coverage_2 hl hu hp
  · exact compact_coverage_3 hl hu hp
  · exact compact_coverage_4 hl hu hp
  · exact compact_coverage_5 hl hu hp
  · exact compact_coverage_6 hl hu hp
  · exact compact_coverage_7 hl hu hp
  · exact compact_coverage_8 hl hu hp
  · exact compact_coverage_9 hl hu hp

theorem rootFloor_le_sqrt {p : ℕ} (hp : p∈compactPrimes) :
    (rootFloor p:ℝ)≤√(p:ℝ) := by
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (compact_coords hp).2.2.1)

theorem logDigit_bound {p : ℕ} (hp : p∈compactPrimes) :
    log p≤(logDigit p:ℝ)*0.693148/8 := by
  have hp' : (7:ℝ)≤p := by exact_mod_cast (compact_coords hp).1
  have hh : (p:ℝ)^8≤(2:ℝ)^(logDigit p) := by exact_mod_cast (compact_coords hp).2.2.2
  have h:=log_le_log (by positivity : 0<(p:ℝ)^8) hh
  rw [log_pow,log_pow] at h
  norm_num at h
  have ht:=mul_le_mul_of_nonneg_left (show log 2≤0.693148 by linarith [log_two_lt_d9]) (show (0:ℝ)≤logDigit p by positivity)
  linarith only [h,ht]

set_option maxHeartbeats 2000000 in
theorem compact_euler_sum :
    (∑ p∈compactPrimes,2/((p:ℝ)*((p:ℝ)-2)))≤0.1261 := by
  norm_num [compactPrimes]

set_option maxHeartbeats 2000000 in
theorem compact_root_sum_rational :
    (∑ p∈compactPrimes,2/((rootFloor p:ℝ)*((p:ℝ)-2)))≤0.5554 := by
  norm_num [compactPrimes,rootFloor]

set_option maxHeartbeats 2000000 in
theorem compact_log_sum_rational :
    (∑ p∈compactPrimes,((logDigit p:ℝ)*0.693148/8)/((p:ℝ)-1)^2)≤0.15769 := by
  norm_num [compactPrimes,logDigit]

theorem compact_root_sum : (∑ p∈compactPrimes,2/(√(p:ℝ)*((p:ℝ)-2)))≤0.5554 := by
  refine (sum_le_sum fun p hp=>?_).trans compact_root_sum_rational
  have hp' : (7:ℝ)≤p := by exact_mod_cast (compact_coords hp).1
  have hr : (0:ℝ)<rootFloor p := by exact_mod_cast (compact_coords hp).2.1
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hr (by linarith))
    (mul_le_mul_of_nonneg_right (rootFloor_le_sqrt hp) (by linarith))

theorem compact_log_sum : (∑ p∈compactPrimes,lossTerm p)≤0.15769 := by
  exact (sum_le_sum fun p hp=>div_le_div_of_nonneg_right (logDigit_bound hp) (sq_nonneg _)).trans compact_log_sum_rational

end
end Second.Frames





