import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row24 : Row45 := ⟨6976,6984,624,2512,1505398419,22604,127,143968111813⟩
theorem dotRow24 : checkFastRow45 row24 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow24 : checkActualRow45 row24 env_mark env_plain=true := by
  apply checkedFastRow45_of row24 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow24
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row24.lo/8+1≤897))
def row25 : Row45 := ⟨6984,6992,624,2512,1505398419,22604,127,145212749230⟩
theorem dotRow25 : checkFastRow45 row25 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow25 : checkActualRow45 row25 env_mark env_plain=true := by
  apply checkedFastRow45_of row25 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow25
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row25.lo/8+1≤897))
def row26 : Row45 := ⟨6992,7000,624,2520,1505398419,22604,127,143064421265⟩
theorem dotRow26 : checkFastRow45 row26 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow26 : checkActualRow45 row26 env_mark env_plain=true := by
  apply checkedFastRow45_of row26 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow26
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row26.lo/8+1≤897))
def row27 : Row45 := ⟨7000,7008,624,2520,1505398419,22604,127,144305675636⟩
theorem dotRow27 : checkFastRow45 row27 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow27 : checkActualRow45 row27 env_mark env_plain=true := by
  apply checkedFastRow45_of row27 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow27
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row27.lo/8+1≤897))
def row28 : Row45 := ⟨7008,7016,624,2520,1505398419,22604,127,145545029640⟩
theorem dotRow28 : checkFastRow45 row28 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow28 : checkActualRow45 row28 env_mark env_plain=true := by
  apply checkedFastRow45_of row28 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow28
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row28.lo/8+1≤897))
def row29 : Row45 := ⟨7016,7024,624,2528,1505398419,22604,127,143407141517⟩
theorem dotRow29 : checkFastRow45 row29 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow29 : checkActualRow45 row29 env_mark env_plain=true := by
  apply checkedFastRow45_of row29 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow29
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row29.lo/8+1≤897))
def row30 : Row45 := ⟨7024,7032,624,2528,1505398419,22604,127,144641155373⟩
theorem dotRow30 : checkFastRow45 row30 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow30 : checkActualRow45 row30 env_mark env_plain=true := by
  apply checkedFastRow45_of row30 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow30
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row30.lo/8+1≤897))
def row31 : Row45 := ⟨7032,7040,624,2528,1505398419,22604,127,145872796271⟩
theorem dotRow31 : checkFastRow45 row31 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow31 : checkActualRow45 row31 env_mark env_plain=true := by
  apply checkedFastRow45_of row31 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow31
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row31.lo/8+1≤897))
end Second.Early.Cert45.G8
