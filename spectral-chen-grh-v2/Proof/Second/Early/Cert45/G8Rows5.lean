import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row40 : Row45 := ⟨7104,7112,624,2560,1505398419,22604,127,143533901304⟩
theorem dotRow40 : checkFastRow45 row40 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow40 : checkActualRow45 row40 env_mark env_plain=true := by
  apply checkedFastRow45_of row40 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow40
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row40.lo/8+1≤897))
def row41 : Row45 := ⟨7112,7120,624,2560,1505398419,22604,127,144743804611⟩
theorem dotRow41 : checkFastRow45 row41 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow41 : checkActualRow45 row41 env_mark env_plain=true := by
  apply checkedFastRow45_of row41 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow41
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row41.lo/8+1≤897))
def row42 : Row45 := ⟨7120,7128,624,2560,1505398419,22604,127,145952230329⟩
theorem dotRow42 : checkFastRow45 row42 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow42 : checkActualRow45 row42 env_mark env_plain=true := by
  apply checkedFastRow45_of row42 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow42
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row42.lo/8+1≤897))
def row43 : Row45 := ⟨7128,7136,624,2568,1505398419,22604,127,143865305092⟩
theorem dotRow43 : checkFastRow45 row43 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow43 : checkActualRow45 row43 env_mark env_plain=true := by
  apply checkedFastRow45_of row43 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow43
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row43.lo/8+1≤897))
def row44 : Row45 := ⟨7136,7144,624,2568,1505398419,22604,127,145064797000⟩
theorem dotRow44 : checkFastRow45 row44 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow44 : checkActualRow45 row44 env_mark env_plain=true := by
  apply checkedFastRow45_of row44 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow44
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row44.lo/8+1≤897))
def row45 : Row45 := ⟨7144,7152,624,2568,1505398419,22604,127,146269526317⟩
theorem dotRow45 : checkFastRow45 row45 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow45 : checkActualRow45 row45 env_mark env_plain=true := by
  apply checkedFastRow45_of row45 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow45
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row45.lo/8+1≤897))
def row46 : Row45 := ⟨7152,7160,624,2576,1505398419,22604,127,144187622803⟩
theorem dotRow46 : checkFastRow45 row46 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow46 : checkActualRow45 row46 env_mark env_plain=true := by
  apply checkedFastRow45_of row46 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow46
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row46.lo/8+1≤897))
def row47 : Row45 := ⟨7160,7168,624,2576,1505398419,22604,127,145379614143⟩
theorem dotRow47 : checkFastRow45 row47 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow47 : checkActualRow45 row47 env_mark env_plain=true := by
  apply checkedFastRow45_of row47 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow47
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row47.lo/8+1≤897))
end Second.Early.Cert45.G8
