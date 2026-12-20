import Second.Early.Cert45.G8
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G8
def row16 : Row45 := ⟨6912,6920,624,2488,1505398419,22604,127,144184997047⟩
theorem dotRow16 : checkFastRow45 row16 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow16 : checkActualRow45 row16 env_mark env_plain=true := by
  apply checkedFastRow45_of row16 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow16
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row16.lo/8+1≤897))
def row17 : Row45 := ⟨6920,6928,624,2488,1505398419,22604,127,145451372801⟩
theorem dotRow17 : checkFastRow45 row17 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow17 : checkActualRow45 row17 env_mark env_plain=true := by
  apply checkedFastRow45_of row17 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow17
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row17.lo/8+1≤897))
def row18 : Row45 := ⟨6928,6936,624,2496,1505398419,22604,127,143273328119⟩
theorem dotRow18 : checkFastRow45 row18 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow18 : checkActualRow45 row18 env_mark env_plain=true := by
  apply checkedFastRow45_of row18 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow18
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row18.lo/8+1≤897))
def row19 : Row45 := ⟨6936,6944,624,2496,1505398419,22604,127,144530222264⟩
theorem dotRow19 : checkFastRow45 row19 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow19 : checkActualRow45 row19 env_mark env_plain=true := by
  apply checkedFastRow45_of row19 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow19
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row19.lo/8+1≤897))
def row20 : Row45 := ⟨6944,6952,624,2496,1505398419,22604,127,145797715202⟩
theorem dotRow20 : checkFastRow45 row20 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow20 : checkActualRow45 row20 env_mark env_plain=true := by
  apply checkedFastRow45_of row20 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow20
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row20.lo/8+1≤897))
def row21 : Row45 := ⟨6952,6960,624,2504,1505398419,22604,127,143624280161⟩
theorem dotRow21 : checkFastRow45 row21 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow21 : checkActualRow45 row21 env_mark env_plain=true := by
  apply checkedFastRow45_of row21 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow21
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row21.lo/8+1≤897))
def row22 : Row45 := ⟨6960,6968,624,2504,1505398419,22604,127,144877102258⟩
theorem dotRow22 : checkFastRow45 row22 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow22 : checkActualRow45 row22 env_mark env_plain=true := by
  apply checkedFastRow45_of row22 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow22
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row22.lo/8+1≤897))
def row23 : Row45 := ⟨6968,6976,624,2512,1505398419,22604,127,142724740626⟩
theorem dotRow23 : checkFastRow45 row23 env_mark env_plain initWord45_ord127 initWord45_sq127=true := by decide +kernel
theorem checkedRow23 : checkActualRow45 row23 env_mark env_plain=true := by
  apply checkedFastRow45_of row23 env_mark env_plain initWord45_ord127 initWord45_sq127 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord127_mass initWord45_sq127_mass _ initWord45_ord127_eq initWord45_sq127_eq dotRow23
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_30) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row23.lo/8+1≤897))
end Second.Early.Cert45.G8
