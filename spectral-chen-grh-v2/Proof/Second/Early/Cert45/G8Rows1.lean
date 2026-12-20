import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row8 : Row45 := ⟨6848,6856,624,2464,1505398419,22604,127,144412520933⟩
theorem dotRow8 : checkFastRow45 row8 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow8 : checkActualRow45 row8 env_mark env_plain=true := by
  apply checkedFastRow45_of row8 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow8
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row8.lo/8+1≤897))
def row9 : Row45 := ⟨6856,6864,624,2472,1505398419,22604,127,142203453022⟩
theorem dotRow9 : checkFastRow45 row9 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow9 : checkActualRow45 row9 env_mark env_plain=true := by
  apply checkedFastRow45_of row9 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow9
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row9.lo/8+1≤897))
def row10 : Row45 := ⟨6864,6872,624,2472,1505398419,22604,127,143483078018⟩
theorem dotRow10 : checkFastRow45 row10 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow10 : checkActualRow45 row10 env_mark env_plain=true := by
  apply checkedFastRow45_of row10 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow10
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row10.lo/8+1≤897))
def row11 : Row45 := ⟨6872,6880,624,2472,1505398419,22604,127,144765481143⟩
theorem dotRow11 : checkFastRow45 row11 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow11 : checkActualRow45 row11 env_mark env_plain=true := by
  apply checkedFastRow45_of row11 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow11
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row11.lo/8+1≤897))
def row12 : Row45 := ⟨6880,6888,624,2480,1505398419,22604,127,142565775696⟩
theorem dotRow12 : checkFastRow45 row12 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow12 : checkActualRow45 row12 env_mark env_plain=true := by
  apply checkedFastRow45_of row12 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow12
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row12.lo/8+1≤897))
def row13 : Row45 := ⟨6888,6896,624,2480,1505398419,22604,127,143842743485⟩
theorem dotRow13 : checkFastRow45 row13 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow13 : checkActualRow45 row13 env_mark env_plain=true := by
  apply checkedFastRow45_of row13 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow13
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row13.lo/8+1≤897))
def row14 : Row45 := ⟨6896,6904,624,2480,1505398419,22604,127,145113130613⟩
theorem dotRow14 : checkFastRow45 row14 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow14 : checkActualRow45 row14 env_mark env_plain=true := by
  apply checkedFastRow45_of row14 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow14
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row14.lo/8+1≤897))
def row15 : Row45 := ⟨6904,6912,624,2488,1505398419,22604,127,142921799319⟩
theorem dotRow15 : checkFastRow45 row15 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow15 : checkActualRow45 row15 env_mark env_plain=true := by
  apply checkedFastRow45_of row15 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow15
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row15.lo/8+1≤897))
end Second.Early.Cert45.G8
