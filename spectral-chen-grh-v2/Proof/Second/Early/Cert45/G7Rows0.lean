import Second.Early.Cert45.G7
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G7
def row0 : Row45 := ⟨6400,6416,624,2304,1505398419,37267,127,143776654364⟩
theorem dotRow0 : checkFastRow45 row0 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow0 : checkActualRow45 row0 env_mark env_plain=true := by
  apply checkedFastRow45_of row0 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow0
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row0.lo/8+1≤849))
def row1 : Row45 := ⟨6416,6432,624,2312,1505398419,36120,127,142745829070⟩
theorem dotRow1 : checkFastRow45 row1 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow1 : checkActualRow45 row1 env_mark env_plain=true := by
  apply checkedFastRow45_of row1 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow1
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row1.lo/8+1≤849))
def row2 : Row45 := ⟨6432,6448,624,2312,1505398419,35009,127,145619223428⟩
theorem dotRow2 : checkFastRow45 row2 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow2 : checkActualRow45 row2 env_mark env_plain=true := by
  apply checkedFastRow45_of row2 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow2
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row2.lo/8+1≤849))
def row3 : Row45 := ⟨6448,6464,624,2320,1505398419,33932,127,144579057552⟩
theorem dotRow3 : checkFastRow45 row3 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow3 : checkActualRow45 row3 env_mark env_plain=true := by
  apply checkedFastRow45_of row3 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow3
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row3.lo/8+1≤849))
def row4 : Row45 := ⟨6464,6480,624,2328,1505398419,32888,127,143551997522⟩
theorem dotRow4 : checkFastRow45 row4 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow4 : checkActualRow45 row4 env_mark env_plain=true := by
  apply checkedFastRow45_of row4 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow4
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row4.lo/8+1≤849))
def row5 : Row45 := ⟨6480,6496,624,2336,1505398419,31876,127,142537147916⟩
theorem dotRow5 : checkFastRow45 row5 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow5 : checkActualRow45 row5 env_mark env_plain=true := by
  apply checkedFastRow45_of row5 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow5
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row5.lo/8+1≤849))
def row6 : Row45 := ⟨6496,6512,624,2336,1505398419,30896,127,145352259377⟩
theorem dotRow6 : checkFastRow45 row6 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow6 : checkActualRow45 row6 env_mark env_plain=true := by
  apply checkedFastRow45_of row6 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow6
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row6.lo/8+1≤849))
def row7 : Row45 := ⟨6512,6528,624,2344,1505398419,29945,127,144332439867⟩
theorem dotRow7 : checkFastRow45 row7 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow7 : checkActualRow45 row7 env_mark env_plain=true := by
  apply checkedFastRow45_of row7 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow7
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row7.lo/8+1≤849))
end Second.Early.Cert45.G7
