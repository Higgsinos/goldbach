import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row0 : Row45 := ⟨6784,6792,624,2440,1505398419,22604,127,144635177568⟩
theorem dotRow0 : checkFastRow45 row0 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow0 : checkActualRow45 row0 env_mark env_plain=true := by
  apply checkedFastRow45_of row0 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow0
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row0.lo/8+1≤897))
def row1 : Row45 := ⟨6792,6800,624,2448,1505398419,22604,127,142393119781⟩
theorem dotRow1 : checkFastRow45 row1 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow1 : checkActualRow45 row1 env_mark env_plain=true := by
  apply checkedFastRow45_of row1 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow1
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row1.lo/8+1≤897))
def row2 : Row45 := ⟨6800,6808,624,2448,1505398419,22604,127,143692353922⟩
theorem dotRow2 : checkFastRow45 row2 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow2 : checkActualRow45 row2 env_mark env_plain=true := by
  apply checkedFastRow45_of row2 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow2
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row2.lo/8+1≤897))
def row3 : Row45 := ⟨6808,6816,624,2448,1505398419,22604,127,144993672571⟩
theorem dotRow3 : checkFastRow45 row3 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow3 : checkActualRow45 row3 env_mark env_plain=true := by
  apply checkedFastRow45_of row3 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow3
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row3.lo/8+1≤897))
def row4 : Row45 := ⟨6816,6824,624,2456,1505398419,22604,127,142767451353⟩
theorem dotRow4 : checkFastRow45 row4 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow4 : checkActualRow45 row4 env_mark env_plain=true := by
  apply checkedFastRow45_of row4 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow4
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row4.lo/8+1≤897))
def row5 : Row45 := ⟨6824,6832,624,2456,1505398419,22604,127,144061870931⟩
theorem dotRow5 : checkFastRow45 row5 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow5 : checkActualRow45 row5 env_mark env_plain=true := by
  apply checkedFastRow45_of row5 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow5
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row5.lo/8+1≤897))
def row6 : Row45 := ⟨6832,6840,624,2456,1505398419,22604,127,145355399346⟩
theorem dotRow6 : checkFastRow45 row6 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow6 : checkActualRow45 row6 env_mark env_plain=true := by
  apply checkedFastRow45_of row6 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow6
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row6.lo/8+1≤897))
def row7 : Row45 := ⟨6840,6848,624,2464,1505398419,22604,127,143129207141⟩
theorem dotRow7 : checkFastRow45 row7 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow7 : checkActualRow45 row7 env_mark env_plain=true := by
  apply checkedFastRow45_of row7 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow7
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row7.lo/8+1≤897))
end Second.Early.Cert45.G8
