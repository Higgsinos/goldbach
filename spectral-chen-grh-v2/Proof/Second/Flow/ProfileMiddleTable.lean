import Second.Flow.ProfileData10
import Second.Flow.ProfileData11
import Second.Flow.ProfileData12
import Second.Flow.ProfileData13
import Second.Flow.ProfileData14
import Second.Flow.ProfileData15
import Second.Flow.ProfileData16
import Second.Flow.ProfileData17
import Second.Flow.ProfileData18
import Second.Flow.ProfileData19
import Second.Flow.ProfileData20
import Second.Flow.ProfileData21
import Second.Flow.ProfileData22
import Second.Flow.ProfileData23
import Second.Flow.ProfileData24
import Second.Flow.ProfileTableLogic
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Compact

/-- The middle ordinary grid is independently closed before the larger
compact groups. -/
def middleGroups : Array ProfileGroup := #[
  ⟨57,32,8,29,156,Data10.requests⟩,
  ⟨58,32,8,29,156,Data11.requests⟩,
  ⟨59,32,8,29,160,Data12.requests⟩,
  ⟨60,32,8,29,160,Data13.requests⟩,
  ⟨61,32,8,29,164,Data14.requests⟩,
  ⟨62,32,8,29,164,Data15.requests⟩,
  ⟨64,32,8,29,172,Data16.requests⟩,
  ⟨67,32,8,29,180,Data17.requests⟩,
  ⟨68,32,8,29,204,Data18.requests⟩,
  ⟨70,32,8,29,208,Data19.requests⟩,
  ⟨74,32,8,29,220,Data20.requests⟩,
  ⟨80,32,8,29,240,Data21.requests⟩,
  ⟨89,32,8,29,268,Data22.requests⟩,
  ⟨99,32,8,29,296,Data23.requests⟩,
  ⟨106,32,8,29,320,Data24.requests⟩
]

def middleGroupAt (j : ℕ) : ProfileGroup := middleGroups[j-10]?.getD ⟨0,0,0,0,0,[]⟩

lemma middle_group_verified (j : ℕ) (hlo : 10≤j) (hhi : j<25) :
    let p:=middleGroupAt j
    compactGroupCheck p.H p.K p.k p.count p.emax p.requests=true := by
  interval_cases j
  · exact Data10.verified
  · exact Data11.verified
  · exact Data12.verified
  · exact Data13.verified
  · exact Data14.verified
  · exact Data15.verified
  · exact Data16.verified
  · exact Data17.verified
  · exact Data18.verified
  · exact Data19.verified
  · exact Data20.verified
  · exact Data21.verified
  · exact Data22.verified
  · exact Data23.verified
  · exact Data24.verified

def middleCellMatch (c : CellData) : Bool := decide (10≤c.group) && cellMatchWith c (middleGroupAt c.group)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem middle_cells_match : (cells.filter (fun c=>c.lo<106*128)).all middleCellMatch=true := by decide +kernel

theorem cell_prices_middle {c : CellData} (hc : c∈cells) (hlo : c.lo<106*128) :
    (packedProfile c.H c.K c.k 29 c.endpoint).1=true ∧
    (∀ a∈wantedPrices c,packedPriceAt (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.negative a.index≤a.upper) ∧
    (∀ a∈wantedTags c,packedTagNum (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.index c.endpoint a.stop≤a.upper) := by
  have hm := List.all_eq_true.mp middle_cells_match c (List.mem_filter.mpr ⟨hc,decide_eq_true hlo⟩)
  simp only [middleCellMatch,Bool.and_eq_true,decide_eq_true_eq] at hm
  have hghi : c.group<25 := by
    have hh:=hm.2
    simp only [cellMatchWith,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1.1
  exact cell_prices_of_match c (middleGroupAt c.group) hm.2 (middle_group_verified c.group hm.1 hghi)

end Second.Flow.Compact
