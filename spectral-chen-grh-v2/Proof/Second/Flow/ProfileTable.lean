import Second.Flow.ProfileData00
import Second.Flow.ProfileData01
import Second.Flow.ProfileData02
import Second.Flow.ProfileData03
import Second.Flow.ProfileData04
import Second.Flow.ProfileData05
import Second.Flow.ProfileData06
import Second.Flow.ProfileData07
import Second.Flow.ProfileData08
import Second.Flow.ProfileData09
import Second.Flow.ProfileTableLogic
import Mathlib.Tactic.IntervalCases

namespace Second.Flow.Compact

def profileGroups : Array ProfileGroup := #[
  ⟨112,32,8,29,336,Data00.requests⟩,
  ⟨122,32,8,29,364,Data01.requests⟩,
  ⟨132,32,8,29,396,Data02.requests⟩,
  ⟨160,32,8,29,488,Data03.requests⟩,
  ⟨228,32,8,29,696,Data04.requests⟩,
  ⟨350,16,8,29,528,Data05.requests⟩,
  ⟨502,8,8,29,376,Data06.requests⟩,
  ⟨900,8,2,29,680,Data07.requests⟩,
  ⟨1600,4,2,29,604,Data08.requests⟩,
  ⟨4600,2,1,29,872,Data09.requests⟩
]

def groupAt (j : ℕ) : ProfileGroup := profileGroups[j]?.getD ⟨0,0,0,0,0,[]⟩

lemma group_verified (j : ℕ) (hj : j<10) :
    let p := groupAt j
    compactGroupCheck p.H p.K p.k p.count p.emax p.requests=true := by
  interval_cases j
  · exact Data00.verified
  · exact Data01.verified
  · exact Data02.verified
  · exact Data03.verified
  · exact Data04.verified
  · exact Data05.verified
  · exact Data06.verified
  · exact Data07.verified
  · exact Data08.verified
  · exact Data09.verified

def cellMatch (c : CellData) : Bool := decide (c.group<10) && cellMatchWith c (groupAt c.group)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cells_match : (cells.filter (fun c=>106*128≤c.lo)).all cellMatch=true := by decide +kernel

theorem cell_prices {c : CellData} (hc : c∈cells) (hl : 106*128≤c.lo) :
    (packedProfile c.H c.K c.k 29 c.endpoint).1=true ∧
    (∀ a∈wantedPrices c,packedPriceAt (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.negative a.index≤a.upper) ∧
    (∀ a∈wantedTags c,packedTagNum (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.index c.endpoint a.stop≤a.upper) := by
  have hm := List.all_eq_true.mp cells_match c (List.mem_filter.mpr ⟨hc,decide_eq_true hl⟩)
  simp only [cellMatch,Bool.and_eq_true,decide_eq_true_eq] at hm
  exact cell_prices_of_match c (groupAt c.group) hm.2 (group_verified c.group hm.1)

end Second.Flow.Compact
