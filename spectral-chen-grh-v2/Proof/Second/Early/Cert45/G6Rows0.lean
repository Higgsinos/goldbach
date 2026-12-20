import Second.Early.Cert45.G6
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G6
def row0 : Row45 := ⟨6144,6160,552,2200,1668210840,61443,73,157002922025⟩
theorem dotRow0 : checkFastRow45 row0 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow0 : checkActualRow45 row0 env_mark env_plain=true := by
  apply checkedFastRow45_of row0 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow0
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row0.lo/8+1≤801))
def row1 : Row45 := ⟨6160,6176,552,2200,1668210840,59552,73,160047495891⟩
theorem dotRow1 : checkFastRow45 row1 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow1 : checkActualRow45 row1 env_mark env_plain=true := by
  apply checkedFastRow45_of row1 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow1
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row1.lo/8+1≤801))
def row2 : Row45 := ⟨6176,6192,552,2208,1668210840,57720,73,158821689471⟩
theorem dotRow2 : checkFastRow45 row2 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow2 : checkActualRow45 row2 env_mark env_plain=true := by
  apply checkedFastRow45_of row2 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow2
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row2.lo/8+1≤801))
def row3 : Row45 := ⟨6192,6208,552,2216,1668210840,55944,73,157789852389⟩
theorem dotRow3 : checkFastRow45 row3 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow3 : checkActualRow45 row3 env_mark env_plain=true := by
  apply checkedFastRow45_of row3 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow3
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row3.lo/8+1≤801))
def row4 : Row45 := ⟨6208,6224,552,2224,1668210840,54223,73,156593690020⟩
theorem dotRow4 : checkFastRow45 row4 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow4 : checkActualRow45 row4 env_mark env_plain=true := by
  apply checkedFastRow45_of row4 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow4
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row4.lo/8+1≤801))
def row5 : Row45 := ⟨6224,6240,552,2224,1668210840,52555,73,159600991068⟩
theorem dotRow5 : checkFastRow45 row5 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow5 : checkActualRow45 row5 env_mark env_plain=true := by
  apply checkedFastRow45_of row5 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow5
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row5.lo/8+1≤801))
def row6 : Row45 := ⟨6240,6256,552,2232,1668210840,50938,73,158436543104⟩
theorem dotRow6 : checkFastRow45 row6 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow6 : checkActualRow45 row6 env_mark env_plain=true := by
  apply checkedFastRow45_of row6 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow6
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row6.lo/8+1≤801))
def row7 : Row45 := ⟨6256,6272,552,2240,1668210840,49371,73,157266995928⟩
theorem dotRow7 : checkFastRow45 row7 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow7 : checkActualRow45 row7 env_mark env_plain=true := by
  apply checkedFastRow45_of row7 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow7
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row7.lo/8+1≤801))
end Second.Early.Cert45.G6
