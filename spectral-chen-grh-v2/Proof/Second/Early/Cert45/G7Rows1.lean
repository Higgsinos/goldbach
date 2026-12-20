import Second.Early.Cert45.G7
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G7
def row8 : Row45 := ⟨6528,6544,624,2352,1505398419,29024,127,143325631379⟩
theorem dotRow8 : checkFastRow45 row8 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow8 : checkActualRow45 row8 env_mark env_plain=true := by
  apply checkedFastRow45_of row8 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow8
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row8.lo/8+1≤849))
def row9 : Row45 := ⟨6544,6560,624,2352,1505398419,28131,127,146122431276⟩
theorem dotRow9 : checkFastRow45 row9 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow9 : checkActualRow45 row9 env_mark env_plain=true := by
  apply checkedFastRow45_of row9 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow9
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row9.lo/8+1≤849))
def row10 : Row45 := ⟨6560,6576,624,2360,1505398419,27265,127,145106312595⟩
theorem dotRow10 : checkFastRow45 row10 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow10 : checkActualRow45 row10 env_mark env_plain=true := by
  apply checkedFastRow45_of row10 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow10
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row10.lo/8+1≤849))
def row11 : Row45 := ⟨6576,6592,624,2368,1505398419,26426,127,144114324523⟩
theorem dotRow11 : checkFastRow45 row11 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow11 : checkActualRow45 row11 env_mark env_plain=true := by
  apply checkedFastRow45_of row11 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow11
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row11.lo/8+1≤849))
def row12 : Row45 := ⟨6592,6608,624,2376,1505398419,25613,127,143123241096⟩
theorem dotRow12 : checkFastRow45 row12 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow12 : checkActualRow45 row12 env_mark env_plain=true := by
  apply checkedFastRow45_of row12 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow12
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row12.lo/8+1≤849))
def row13 : Row45 := ⟨6608,6624,624,2376,1505398419,24825,127,145864725991⟩
theorem dotRow13 : checkFastRow45 row13 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow13 : checkActualRow45 row13 env_mark env_plain=true := by
  apply checkedFastRow45_of row13 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow13
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row13.lo/8+1≤849))
def row14 : Row45 := ⟨6624,6640,624,2384,1505398419,24062,127,144869694141⟩
theorem dotRow14 : checkFastRow45 row14 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow14 : checkActualRow45 row14 env_mark env_plain=true := by
  apply checkedFastRow45_of row14 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow14
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row14.lo/8+1≤849))
def row15 : Row45 := ⟨6640,6656,624,2392,1505398419,23321,127,143885130490⟩
theorem dotRow15 : checkFastRow45 row15 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow15 : checkActualRow45 row15 env_mark env_plain=true := by
  apply checkedFastRow45_of row15 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow15
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row15.lo/8+1≤849))
end Second.Early.Cert45.G7
