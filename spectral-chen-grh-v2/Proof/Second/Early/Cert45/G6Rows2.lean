import Second.Early.Cert45.G6
import Second.Early.FortyWordPrice
open Second.Early Second.Flow SpectralChen.Lanes
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Second.Early.Cert45.G6
def row16 : Row45 := ⟨6368,6376,552,2280,1668210840,39671,73,155597048179⟩
theorem dotRow16 : checkFastRow45 row16 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow16 : checkActualRow45 row16 env_mark env_plain=true := by
  apply checkedFastRow45_of row16 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow16
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row16.lo/8+1≤801))
def row17 : Row45 := ⟨6376,6384,552,2288,1668210840,39671,73,153072502374⟩
theorem dotRow17 : checkFastRow45 row17 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow17 : checkActualRow45 row17 env_mark env_plain=true := by
  apply checkedFastRow45_of row17 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow17
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row17.lo/8+1≤801))
def row18 : Row45 := ⟨6384,6392,552,2288,1668210840,38450,73,154481416866⟩
theorem dotRow18 : checkFastRow45 row18 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow18 : checkActualRow45 row18 env_mark env_plain=true := by
  apply checkedFastRow45_of row18 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow18
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row18.lo/8+1≤801))
def row19 : Row45 := ⟨6392,6400,552,2288,1668210840,38450,73,155902392248⟩
theorem dotRow19 : checkFastRow45 row19 env_mark env_plain initWord45_ord73 initWord45_sq73=true := by decide +kernel
theorem checkedRow19 : checkActualRow45 row19 env_mark env_plain=true := by
  apply checkedFastRow45_of row19 env_mark env_plain initWord45_ord73 initWord45_sq73 (by decide) (by decide) (by decide) (by decide) (by decide) initWord45_ord73_mass initWord45_sq73_mass _ initWord45_ord73_eq initWord45_sq73_eq dotRow19
  have hh := packedEnvelope_small (PackedGrid.fit_of_ok ok_mark_20) false
  rw [env_eq_mark] at hh
  intro j hj
  exact hh j (hj.trans_le (by decide : row19.lo/8+1≤801))
end Second.Early.Cert45.G6
