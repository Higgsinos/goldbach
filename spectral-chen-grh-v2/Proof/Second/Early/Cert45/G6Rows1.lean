import Second.Early.Cert45.G6
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G6
def row8 : Row45 := ⟨6272,6288,552,2248,1668210840,47852,73,156104476877⟩
theorem dotRow8 : checkFastRow45 row8 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow8 : checkActualRow45 row8 env_mark env_plain=true := by
  apply checkedFastRow45_of row8 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow8
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row8.lo/8+1≤801))
def row9 : Row45 := ⟨6288,6304,552,2248,1668210840,46379,73,159032800871⟩
theorem dotRow9 : checkFastRow45 row9 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow9 : checkActualRow45 row9 env_mark env_plain=true := by
  apply checkedFastRow45_of row9 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow9
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row9.lo/8+1≤801))
def row10 : Row45 := ⟨6304,6320,552,2256,1668210840,44953,73,157889292884⟩
theorem dotRow10 : checkFastRow45 row10 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow10 : checkActualRow45 row10 env_mark env_plain=true := by
  apply checkedFastRow45_of row10 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow10
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row10.lo/8+1≤801))
def row11 : Row45 := ⟨6320,6336,552,2264,1668210840,43569,73,156737722697⟩
theorem dotRow11 : checkFastRow45 row11 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow11 : checkActualRow45 row11 env_mark env_plain=true := by
  apply checkedFastRow45_of row11 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow11
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row11.lo/8+1≤801))
def row12 : Row45 := ⟨6336,6344,552,2272,1668210840,42229,73,153864235641⟩
theorem dotRow12 : checkFastRow45 row12 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow12 : checkActualRow45 row12 env_mark env_plain=true := by
  apply checkedFastRow45_of row12 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow12
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row12.lo/8+1≤801))
def row13 : Row45 := ⟨6344,6352,552,2272,1668210840,42229,73,155301805174⟩
theorem dotRow13 : checkFastRow45 row13 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow13 : checkActualRow45 row13 env_mark env_plain=true := by
  apply checkedFastRow45_of row13 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow13
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row13.lo/8+1≤801))
def row14 : Row45 := ⟨6352,6360,552,2272,1668210840,40930,73,156732116706⟩
theorem dotRow14 : checkFastRow45 row14 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow14 : checkActualRow45 row14 env_mark env_plain=true := by
  apply checkedFastRow45_of row14 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow14
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row14.lo/8+1≤801))
def row15 : Row45 := ⟨6360,6368,552,2280,1668210840,40930,73,154179332146⟩
theorem dotRow15 : checkFastRow45 row15 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow15 : checkActualRow45 row15 env_mark env_plain=true := by
  apply checkedFastRow45_of row15 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow15
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row15.lo/8+1≤801))
end Second.Early.Cert45.G6
