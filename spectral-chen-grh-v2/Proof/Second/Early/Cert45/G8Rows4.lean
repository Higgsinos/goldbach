import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row32 : Row45 := ⟨7040,7048,624,2536,1505398419,22604,127,143741734747⟩
theorem dotRow32 : checkFastRow45 row32 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow32 : checkActualRow45 row32 env_mark env_plain=true := by
  apply checkedFastRow45_of row32 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow32
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row32.lo/8+1≤897))
def row33 : Row45 := ⟨7048,7056,624,2536,1505398419,22604,127,144964442830⟩
theorem dotRow33 : checkFastRow45 row33 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow33 : checkActualRow45 row33 env_mark env_plain=true := by
  apply checkedFastRow45_of row33 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow33
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row33.lo/8+1≤897))
def row34 : Row45 := ⟨7056,7064,624,2544,1505398419,22604,127,142861576616⟩
theorem dotRow34 : checkFastRow45 row34 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow34 : checkActualRow45 row34 env_mark env_plain=true := by
  apply checkedFastRow45_of row34 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow34
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row34.lo/8+1≤897))
def row35 : Row45 := ⟨7064,7072,624,2544,1505398419,22604,127,144077027512⟩
theorem dotRow35 : checkFastRow45 row35 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow35 : checkActualRow45 row35 env_mark env_plain=true := by
  apply checkedFastRow45_of row35 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow35
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row35.lo/8+1≤897))
def row36 : Row45 := ⟨7072,7080,624,2544,1505398419,22604,127,145301867040⟩
theorem dotRow36 : checkFastRow45 row36 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow36 : checkActualRow45 row36 env_mark env_plain=true := by
  apply checkedFastRow45_of row36 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow36
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row36.lo/8+1≤897))
def row37 : Row45 := ⟨7080,7088,624,2552,1505398419,22604,127,143195127117⟩
theorem dotRow37 : checkFastRow45 row37 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow37 : checkActualRow45 row37 env_mark env_plain=true := by
  apply checkedFastRow45_of row37 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow37
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row37.lo/8+1≤897))
def row38 : Row45 := ⟨7088,7096,624,2552,1505398419,22604,127,144408494920⟩
theorem dotRow38 : checkFastRow45 row38 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow38 : checkActualRow45 row38 env_mark env_plain=true := by
  apply checkedFastRow45_of row38 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow38
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row38.lo/8+1≤897))
def row39 : Row45 := ⟨7096,7104,624,2552,1505398419,22604,127,145627338322⟩
theorem dotRow39 : checkFastRow45 row39 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow39 : checkActualRow45 row39 env_mark env_plain=true := by
  apply checkedFastRow45_of row39 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow39
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row39.lo/8+1≤897))
end Second.Early.Cert45.G8
