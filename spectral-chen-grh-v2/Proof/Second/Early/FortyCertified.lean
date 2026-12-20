import Second.Early.FortyCoverage
import Second.Early.Cert45.G0
import Second.Early.Cert45.G1
import Second.Early.Cert45.G2
import Second.Early.Cert45.G3
import Second.Early.Cert45.G4
import Second.Early.Cert45.G5
import Second.Early.Cert45.G6Rows
import Second.Early.Cert45.G7Rows
import Second.Early.Cert45.G8Rows

/-! Every forty-two through fifty-six packed stage and scalar row comparison has an individual kernel certificate. -/
namespace Second.Early
open Cert45
theorem checked45_0 : G0.g.checked=true := by
  exact Group45.checked_of_snapshots G0.g _ _ _ _ G0.profile_mark G0.profile_plain G0.env_eq_mark G0.env_eq_plain G0.checked_rows

theorem checked45_1 : G1.g.checked=true := by
  exact Group45.checked_of_snapshots G1.g _ _ _ _ G1.profile_mark G1.profile_plain G1.env_eq_mark G1.env_eq_plain G1.checked_rows

theorem checked45_2 : G2.g.checked=true := by
  exact Group45.checked_of_snapshots G2.g _ _ _ _ G2.profile_mark G2.profile_plain G2.env_eq_mark G2.env_eq_plain G2.checked_rows

theorem checked45_3 : G3.g.checked=true := by
  exact Group45.checked_of_snapshots G3.g _ _ _ _ G3.profile_mark G3.profile_plain G3.env_eq_mark G3.env_eq_plain G3.checked_rows

theorem checked45_4 : G4.g.checked=true := by
  exact Group45.checked_of_snapshots G4.g _ _ _ _ G4.profile_mark G4.profile_plain G4.env_eq_mark G4.env_eq_plain G4.checked_rows

theorem checked45_5 : G5.g.checked=true := by
  exact Group45.checked_of_snapshots G5.g _ _ _ _ G5.profile_mark G5.profile_plain G5.env_eq_mark G5.env_eq_plain G5.checked_rows

theorem checked45_6 : G6.g.checked=true := by
  exact Group45.checked_of_snapshots G6.g _ _ _ _ G6.profile_mark G6.profile_plain G6.env_eq_mark G6.env_eq_plain G6.checked_rows

theorem checked45_7 : G7.g.checked=true := by
  exact Group45.checked_of_snapshots G7.g _ _ _ _ G7.profile_mark G7.profile_plain G7.env_eq_mark G7.env_eq_plain G7.checked_rows

theorem checked45_8 : G8.g.checked=true := by
  exact Group45.checked_of_snapshots G8.g _ _ _ _ G8.profile_mark G8.profile_plain G8.env_eq_mark G8.env_eq_plain G8.checked_rows

theorem checked45_all : groups45.all Group45.checked=true := by
  change [G0.g,G1.g,G2.g,G3.g,G4.g,G5.g,G6.g,G7.g,G8.g].all Group45.checked=true
  simp only [List.all_cons,List.all_nil,
checked45_0,checked45_1,checked45_2,checked45_3,checked45_4,checked45_5,checked45_6,checked45_7,checked45_8,Bool.true_and]

theorem checked45 (g : Group45) (hg : g ∈ groups45) : g.checked=true :=
  List.all_eq_true.mp checked45_all g hg

end Second.Early
