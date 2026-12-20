import Second.Early.Cert45.G7
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G7
def row16 : Row45 := ⟨6656,6664,624,2400,1505398419,22604,127,141312920834⟩
theorem dotRow16 : checkFastRow45 row16 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow16 : checkActualRow45 row16 env_mark env_plain=true := by
  apply checkedFastRow45_of row16 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow16
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row16.lo/8+1≤849))
def row17 : Row45 := ⟨6664,6672,624,2400,1505398419,22604,127,142651585268⟩
theorem dotRow17 : checkFastRow45 row17 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow17 : checkActualRow45 row17 env_mark env_plain=true := by
  apply checkedFastRow45_of row17 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow17
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row17.lo/8+1≤849))
def row18 : Row45 := ⟨6672,6680,624,2400,1505398419,22604,127,143992828763⟩
theorem dotRow18 : checkFastRow45 row18 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow18 : checkActualRow45 row18 env_mark env_plain=true := by
  apply checkedFastRow45_of row18 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow18
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row18.lo/8+1≤849))
def row19 : Row45 := ⟨6680,6688,624,2408,1505398419,22604,127,141698670287⟩
theorem dotRow19 : checkFastRow45 row19 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow19 : checkActualRow45 row19 env_mark env_plain=true := by
  apply checkedFastRow45_of row19 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow19
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row19.lo/8+1≤849))
def row20 : Row45 := ⟨6688,6696,624,2408,1505398419,22604,127,143034870574⟩
theorem dotRow20 : checkFastRow45 row20 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow20 : checkActualRow45 row20 env_mark env_plain=true := by
  apply checkedFastRow45_of row20 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow20
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row20.lo/8+1≤849))
def row21 : Row45 := ⟨6696,6704,624,2408,1505398419,22604,127,144375564623⟩
theorem dotRow21 : checkFastRow45 row21 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow21 : checkActualRow45 row21 env_mark env_plain=true := by
  apply checkedFastRow45_of row21 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow21
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row21.lo/8+1≤849))
def row22 : Row45 := ⟨6704,6712,624,2416,1505398419,22604,127,142082436129⟩
theorem dotRow22 : checkFastRow45 row22 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow22 : checkActualRow45 row22 env_mark env_plain=true := by
  apply checkedFastRow45_of row22 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow22
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row22.lo/8+1≤849))
def row23 : Row45 := ⟨6712,6720,624,2416,1505398419,22604,127,143410605487⟩
theorem dotRow23 : checkFastRow45 row23 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow23 : checkActualRow45 row23 env_mark env_plain=true := by
  apply checkedFastRow45_of row23 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow23
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row23.lo/8+1≤849))
end Second.Early.Cert45.G7
