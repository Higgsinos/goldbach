import Second.Frames.MiddlePrefixHighData00
import Second.Frames.MiddlePrefixHighData01
import Second.Frames.MiddlePrefixHighData02
import Second.Frames.MiddlePrefixHighData03
import Second.Frames.MiddlePrefixHighData04
import Second.Frames.MiddlePrefixHighData05
import Second.Frames.MiddlePrefixHighData06
import Second.Frames.MiddlePrefixHighData07
namespace Second.Frames.MiddlePrefixHigh
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000


theorem appendValid {xs ys : List PrefixTicket} (hx : ∀ r∈xs,r.valid) (hy : ∀ r∈ys,r.valid) : ∀ r∈xs++ys,r.valid := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem seed000_valid : seed000.valid := by
  change PrefixTicket.zero.valid
  exact PrefixTicket.zero_valid
theorem checked000_ordinary : PrefixTicket.check seed000 block000=true := PrefixTicket.fastVectorCheck_implies checked000
theorem block000_valid : ∀ r∈block000,r.valid := PrefixTicket.checked_valid seed000_valid checked000_ordinary

theorem seed001_valid : seed001.valid := by
  have h : seed001=block000.getLastD seed000 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed000_valid checked000_ordinary
theorem checked001_ordinary : PrefixTicket.check seed001 block001=true := PrefixTicket.fastVectorCheck_implies checked001
theorem block001_valid : ∀ r∈block001,r.valid := PrefixTicket.checked_valid seed001_valid checked001_ordinary

theorem seed002_valid : seed002.valid := by
  have h : seed002=block001.getLastD seed001 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed001_valid checked001_ordinary
theorem checked002_ordinary : PrefixTicket.check seed002 block002=true := PrefixTicket.fastVectorCheck_implies checked002
theorem block002_valid : ∀ r∈block002,r.valid := PrefixTicket.checked_valid seed002_valid checked002_ordinary

theorem seed003_valid : seed003.valid := by
  have h : seed003=block002.getLastD seed002 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed002_valid checked002_ordinary
theorem checked003_ordinary : PrefixTicket.check seed003 block003=true := PrefixTicket.fastVectorCheck_implies checked003
theorem block003_valid : ∀ r∈block003,r.valid := PrefixTicket.checked_valid seed003_valid checked003_ordinary

theorem seed004_valid : seed004.valid := by
  have h : seed004=block003.getLastD seed003 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed003_valid checked003_ordinary
theorem checked004_ordinary : PrefixTicket.check seed004 block004=true := PrefixTicket.fastVectorCheck_implies checked004
theorem block004_valid : ∀ r∈block004,r.valid := PrefixTicket.checked_valid seed004_valid checked004_ordinary

theorem seed005_valid : seed005.valid := by
  have h : seed005=block004.getLastD seed004 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed004_valid checked004_ordinary
theorem checked005_ordinary : PrefixTicket.check seed005 block005=true := PrefixTicket.fastVectorCheck_implies checked005
theorem block005_valid : ∀ r∈block005,r.valid := PrefixTicket.checked_valid seed005_valid checked005_ordinary

theorem seed006_valid : seed006.valid := by
  have h : seed006=block005.getLastD seed005 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed005_valid checked005_ordinary
theorem checked006_ordinary : PrefixTicket.check seed006 block006=true := PrefixTicket.fastVectorCheck_implies checked006
theorem block006_valid : ∀ r∈block006,r.valid := PrefixTicket.checked_valid seed006_valid checked006_ordinary

theorem seed007_valid : seed007.valid := by
  have h : seed007=block006.getLastD seed006 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed006_valid checked006_ordinary
theorem checked007_ordinary : PrefixTicket.check seed007 block007=true := PrefixTicket.fastVectorCheck_implies checked007
theorem block007_valid : ∀ r∈block007,r.valid := PrefixTicket.checked_valid seed007_valid checked007_ordinary

theorem seed008_valid : seed008.valid := by
  have h : seed008=block007.getLastD seed007 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed007_valid checked007_ordinary
theorem checked008_ordinary : PrefixTicket.check seed008 block008=true := PrefixTicket.fastVectorCheck_implies checked008
theorem block008_valid : ∀ r∈block008,r.valid := PrefixTicket.checked_valid seed008_valid checked008_ordinary

theorem seed009_valid : seed009.valid := by
  have h : seed009=block008.getLastD seed008 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed008_valid checked008_ordinary
theorem checked009_ordinary : PrefixTicket.check seed009 block009=true := PrefixTicket.fastVectorCheck_implies checked009
theorem block009_valid : ∀ r∈block009,r.valid := PrefixTicket.checked_valid seed009_valid checked009_ordinary

theorem seed010_valid : seed010.valid := by
  have h : seed010=block009.getLastD seed009 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed009_valid checked009_ordinary
theorem checked010_ordinary : PrefixTicket.check seed010 block010=true := PrefixTicket.fastVectorCheck_implies checked010
theorem block010_valid : ∀ r∈block010,r.valid := PrefixTicket.checked_valid seed010_valid checked010_ordinary

theorem seed011_valid : seed011.valid := by
  have h : seed011=block010.getLastD seed010 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed010_valid checked010_ordinary
theorem checked011_ordinary : PrefixTicket.check seed011 block011=true := PrefixTicket.fastVectorCheck_implies checked011
theorem block011_valid : ∀ r∈block011,r.valid := PrefixTicket.checked_valid seed011_valid checked011_ordinary

theorem seed012_valid : seed012.valid := by
  have h : seed012=block011.getLastD seed011 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed011_valid checked011_ordinary
theorem checked012_ordinary : PrefixTicket.check seed012 block012=true := PrefixTicket.fastVectorCheck_implies checked012
theorem block012_valid : ∀ r∈block012,r.valid := PrefixTicket.checked_valid seed012_valid checked012_ordinary

theorem seed013_valid : seed013.valid := by
  have h : seed013=block012.getLastD seed012 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed012_valid checked012_ordinary
theorem checked013_ordinary : PrefixTicket.check seed013 block013=true := PrefixTicket.fastVectorCheck_implies checked013
theorem block013_valid : ∀ r∈block013,r.valid := PrefixTicket.checked_valid seed013_valid checked013_ordinary

theorem seed014_valid : seed014.valid := by
  have h : seed014=block013.getLastD seed013 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed013_valid checked013_ordinary
theorem checked014_ordinary : PrefixTicket.check seed014 block014=true := PrefixTicket.fastVectorCheck_implies checked014
theorem block014_valid : ∀ r∈block014,r.valid := PrefixTicket.checked_valid seed014_valid checked014_ordinary

theorem seed015_valid : seed015.valid := by
  have h : seed015=block014.getLastD seed014 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed014_valid checked014_ordinary
theorem checked015_ordinary : PrefixTicket.check seed015 block015=true := PrefixTicket.fastVectorCheck_implies checked015
theorem block015_valid : ∀ r∈block015,r.valid := PrefixTicket.checked_valid seed015_valid checked015_ordinary

theorem seed016_valid : seed016.valid := by
  have h : seed016=block015.getLastD seed015 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed015_valid checked015_ordinary
theorem checked016_ordinary : PrefixTicket.check seed016 block016=true := PrefixTicket.fastVectorCheck_implies checked016
theorem block016_valid : ∀ r∈block016,r.valid := PrefixTicket.checked_valid seed016_valid checked016_ordinary

theorem seed017_valid : seed017.valid := by
  have h : seed017=block016.getLastD seed016 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed016_valid checked016_ordinary
theorem checked017_ordinary : PrefixTicket.check seed017 block017=true := PrefixTicket.fastVectorCheck_implies checked017
theorem block017_valid : ∀ r∈block017,r.valid := PrefixTicket.checked_valid seed017_valid checked017_ordinary

theorem seed018_valid : seed018.valid := by
  have h : seed018=block017.getLastD seed017 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed017_valid checked017_ordinary
theorem checked018_ordinary : PrefixTicket.check seed018 block018=true := PrefixTicket.fastVectorCheck_implies checked018
theorem block018_valid : ∀ r∈block018,r.valid := PrefixTicket.checked_valid seed018_valid checked018_ordinary

theorem seed019_valid : seed019.valid := by
  have h : seed019=block018.getLastD seed018 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed018_valid checked018_ordinary
theorem checked019_ordinary : PrefixTicket.check seed019 block019=true := PrefixTicket.fastVectorCheck_implies checked019
theorem block019_valid : ∀ r∈block019,r.valid := PrefixTicket.checked_valid seed019_valid checked019_ordinary

theorem seed020_valid : seed020.valid := by
  have h : seed020=block019.getLastD seed019 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed019_valid checked019_ordinary
theorem checked020_ordinary : PrefixTicket.check seed020 block020=true := PrefixTicket.fastVectorCheck_implies checked020
theorem block020_valid : ∀ r∈block020,r.valid := PrefixTicket.checked_valid seed020_valid checked020_ordinary

theorem seed021_valid : seed021.valid := by
  have h : seed021=block020.getLastD seed020 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed020_valid checked020_ordinary
theorem checked021_ordinary : PrefixTicket.check seed021 block021=true := PrefixTicket.fastVectorCheck_implies checked021
theorem block021_valid : ∀ r∈block021,r.valid := PrefixTicket.checked_valid seed021_valid checked021_ordinary

theorem seed022_valid : seed022.valid := by
  have h : seed022=block021.getLastD seed021 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed021_valid checked021_ordinary
theorem checked022_ordinary : PrefixTicket.check seed022 block022=true := PrefixTicket.fastVectorCheck_implies checked022
theorem block022_valid : ∀ r∈block022,r.valid := PrefixTicket.checked_valid seed022_valid checked022_ordinary

theorem seed023_valid : seed023.valid := by
  have h : seed023=block022.getLastD seed022 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed022_valid checked022_ordinary
theorem checked023_ordinary : PrefixTicket.check seed023 block023=true := PrefixTicket.fastVectorCheck_implies checked023
theorem block023_valid : ∀ r∈block023,r.valid := PrefixTicket.checked_valid seed023_valid checked023_ordinary

def group00 : List PrefixTicket := (block000 ++ (block001 ++ (block002 ++ (block003 ++ (block004 ++ (block005 ++ (block006 ++ (block007 ++ (block008 ++ (block009 ++ (block010 ++ (block011 ++ (block012 ++ (block013 ++ (block014 ++ (block015 ++ (block016 ++ (block017 ++ (block018 ++ (block019 ++ (block020 ++ (block021 ++ (block022 ++ block023)))))))))))))))))))))))
theorem group00_valid : ∀ r∈group00,r.valid := appendValid block000_valid (appendValid block001_valid (appendValid block002_valid (appendValid block003_valid (appendValid block004_valid (appendValid block005_valid (appendValid block006_valid (appendValid block007_valid (appendValid block008_valid (appendValid block009_valid (appendValid block010_valid (appendValid block011_valid (appendValid block012_valid (appendValid block013_valid (appendValid block014_valid (appendValid block015_valid (appendValid block016_valid (appendValid block017_valid (appendValid block018_valid (appendValid block019_valid (appendValid block020_valid (appendValid block021_valid (appendValid block022_valid (block023_valid)))))))))))))))))))))))



theorem seed024_valid : seed024.valid := by
  have h : seed024=block023.getLastD seed023 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed023_valid checked023_ordinary
theorem checked024_ordinary : PrefixTicket.check seed024 block024=true := PrefixTicket.fastVectorCheck_implies checked024
theorem block024_valid : ∀ r∈block024,r.valid := PrefixTicket.checked_valid seed024_valid checked024_ordinary

theorem seed025_valid : seed025.valid := by
  have h : seed025=block024.getLastD seed024 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed024_valid checked024_ordinary
theorem checked025_ordinary : PrefixTicket.check seed025 block025=true := PrefixTicket.fastVectorCheck_implies checked025
theorem block025_valid : ∀ r∈block025,r.valid := PrefixTicket.checked_valid seed025_valid checked025_ordinary

theorem seed026_valid : seed026.valid := by
  have h : seed026=block025.getLastD seed025 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed025_valid checked025_ordinary
theorem checked026_ordinary : PrefixTicket.check seed026 block026=true := PrefixTicket.fastVectorCheck_implies checked026
theorem block026_valid : ∀ r∈block026,r.valid := PrefixTicket.checked_valid seed026_valid checked026_ordinary

theorem seed027_valid : seed027.valid := by
  have h : seed027=block026.getLastD seed026 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed026_valid checked026_ordinary
theorem checked027_ordinary : PrefixTicket.check seed027 block027=true := PrefixTicket.fastVectorCheck_implies checked027
theorem block027_valid : ∀ r∈block027,r.valid := PrefixTicket.checked_valid seed027_valid checked027_ordinary

theorem seed028_valid : seed028.valid := by
  have h : seed028=block027.getLastD seed027 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed027_valid checked027_ordinary
theorem checked028_ordinary : PrefixTicket.check seed028 block028=true := PrefixTicket.fastVectorCheck_implies checked028
theorem block028_valid : ∀ r∈block028,r.valid := PrefixTicket.checked_valid seed028_valid checked028_ordinary

theorem seed029_valid : seed029.valid := by
  have h : seed029=block028.getLastD seed028 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed028_valid checked028_ordinary
theorem checked029_ordinary : PrefixTicket.check seed029 block029=true := PrefixTicket.fastVectorCheck_implies checked029
theorem block029_valid : ∀ r∈block029,r.valid := PrefixTicket.checked_valid seed029_valid checked029_ordinary

theorem seed030_valid : seed030.valid := by
  have h : seed030=block029.getLastD seed029 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed029_valid checked029_ordinary
theorem checked030_ordinary : PrefixTicket.check seed030 block030=true := PrefixTicket.fastVectorCheck_implies checked030
theorem block030_valid : ∀ r∈block030,r.valid := PrefixTicket.checked_valid seed030_valid checked030_ordinary

theorem seed031_valid : seed031.valid := by
  have h : seed031=block030.getLastD seed030 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed030_valid checked030_ordinary
theorem checked031_ordinary : PrefixTicket.check seed031 block031=true := PrefixTicket.fastVectorCheck_implies checked031
theorem block031_valid : ∀ r∈block031,r.valid := PrefixTicket.checked_valid seed031_valid checked031_ordinary

theorem seed032_valid : seed032.valid := by
  have h : seed032=block031.getLastD seed031 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed031_valid checked031_ordinary
theorem checked032_ordinary : PrefixTicket.check seed032 block032=true := PrefixTicket.fastVectorCheck_implies checked032
theorem block032_valid : ∀ r∈block032,r.valid := PrefixTicket.checked_valid seed032_valid checked032_ordinary

theorem seed033_valid : seed033.valid := by
  have h : seed033=block032.getLastD seed032 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed032_valid checked032_ordinary
theorem checked033_ordinary : PrefixTicket.check seed033 block033=true := PrefixTicket.fastVectorCheck_implies checked033
theorem block033_valid : ∀ r∈block033,r.valid := PrefixTicket.checked_valid seed033_valid checked033_ordinary

theorem seed034_valid : seed034.valid := by
  have h : seed034=block033.getLastD seed033 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed033_valid checked033_ordinary
theorem checked034_ordinary : PrefixTicket.check seed034 block034=true := PrefixTicket.fastVectorCheck_implies checked034
theorem block034_valid : ∀ r∈block034,r.valid := PrefixTicket.checked_valid seed034_valid checked034_ordinary

theorem seed035_valid : seed035.valid := by
  have h : seed035=block034.getLastD seed034 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed034_valid checked034_ordinary
theorem checked035_ordinary : PrefixTicket.check seed035 block035=true := PrefixTicket.fastVectorCheck_implies checked035
theorem block035_valid : ∀ r∈block035,r.valid := PrefixTicket.checked_valid seed035_valid checked035_ordinary

theorem seed036_valid : seed036.valid := by
  have h : seed036=block035.getLastD seed035 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed035_valid checked035_ordinary
theorem checked036_ordinary : PrefixTicket.check seed036 block036=true := PrefixTicket.fastVectorCheck_implies checked036
theorem block036_valid : ∀ r∈block036,r.valid := PrefixTicket.checked_valid seed036_valid checked036_ordinary

theorem seed037_valid : seed037.valid := by
  have h : seed037=block036.getLastD seed036 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed036_valid checked036_ordinary
theorem checked037_ordinary : PrefixTicket.check seed037 block037=true := PrefixTicket.fastVectorCheck_implies checked037
theorem block037_valid : ∀ r∈block037,r.valid := PrefixTicket.checked_valid seed037_valid checked037_ordinary

theorem seed038_valid : seed038.valid := by
  have h : seed038=block037.getLastD seed037 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed037_valid checked037_ordinary
theorem checked038_ordinary : PrefixTicket.check seed038 block038=true := PrefixTicket.fastVectorCheck_implies checked038
theorem block038_valid : ∀ r∈block038,r.valid := PrefixTicket.checked_valid seed038_valid checked038_ordinary

theorem seed039_valid : seed039.valid := by
  have h : seed039=block038.getLastD seed038 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed038_valid checked038_ordinary
theorem checked039_ordinary : PrefixTicket.check seed039 block039=true := PrefixTicket.fastVectorCheck_implies checked039
theorem block039_valid : ∀ r∈block039,r.valid := PrefixTicket.checked_valid seed039_valid checked039_ordinary

theorem seed040_valid : seed040.valid := by
  have h : seed040=block039.getLastD seed039 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed039_valid checked039_ordinary
theorem checked040_ordinary : PrefixTicket.check seed040 block040=true := PrefixTicket.fastVectorCheck_implies checked040
theorem block040_valid : ∀ r∈block040,r.valid := PrefixTicket.checked_valid seed040_valid checked040_ordinary

theorem seed041_valid : seed041.valid := by
  have h : seed041=block040.getLastD seed040 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed040_valid checked040_ordinary
theorem checked041_ordinary : PrefixTicket.check seed041 block041=true := PrefixTicket.fastVectorCheck_implies checked041
theorem block041_valid : ∀ r∈block041,r.valid := PrefixTicket.checked_valid seed041_valid checked041_ordinary

theorem seed042_valid : seed042.valid := by
  have h : seed042=block041.getLastD seed041 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed041_valid checked041_ordinary
theorem checked042_ordinary : PrefixTicket.check seed042 block042=true := PrefixTicket.fastVectorCheck_implies checked042
theorem block042_valid : ∀ r∈block042,r.valid := PrefixTicket.checked_valid seed042_valid checked042_ordinary

theorem seed043_valid : seed043.valid := by
  have h : seed043=block042.getLastD seed042 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed042_valid checked042_ordinary
theorem checked043_ordinary : PrefixTicket.check seed043 block043=true := PrefixTicket.fastVectorCheck_implies checked043
theorem block043_valid : ∀ r∈block043,r.valid := PrefixTicket.checked_valid seed043_valid checked043_ordinary

theorem seed044_valid : seed044.valid := by
  have h : seed044=block043.getLastD seed043 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed043_valid checked043_ordinary
theorem checked044_ordinary : PrefixTicket.check seed044 block044=true := PrefixTicket.fastVectorCheck_implies checked044
theorem block044_valid : ∀ r∈block044,r.valid := PrefixTicket.checked_valid seed044_valid checked044_ordinary

theorem seed045_valid : seed045.valid := by
  have h : seed045=block044.getLastD seed044 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed044_valid checked044_ordinary
theorem checked045_ordinary : PrefixTicket.check seed045 block045=true := PrefixTicket.fastVectorCheck_implies checked045
theorem block045_valid : ∀ r∈block045,r.valid := PrefixTicket.checked_valid seed045_valid checked045_ordinary

theorem seed046_valid : seed046.valid := by
  have h : seed046=block045.getLastD seed045 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed045_valid checked045_ordinary
theorem checked046_ordinary : PrefixTicket.check seed046 block046=true := PrefixTicket.fastVectorCheck_implies checked046
theorem block046_valid : ∀ r∈block046,r.valid := PrefixTicket.checked_valid seed046_valid checked046_ordinary

theorem seed047_valid : seed047.valid := by
  have h : seed047=block046.getLastD seed046 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed046_valid checked046_ordinary
theorem checked047_ordinary : PrefixTicket.check seed047 block047=true := PrefixTicket.fastVectorCheck_implies checked047
theorem block047_valid : ∀ r∈block047,r.valid := PrefixTicket.checked_valid seed047_valid checked047_ordinary

def group01 : List PrefixTicket := (block024 ++ (block025 ++ (block026 ++ (block027 ++ (block028 ++ (block029 ++ (block030 ++ (block031 ++ (block032 ++ (block033 ++ (block034 ++ (block035 ++ (block036 ++ (block037 ++ (block038 ++ (block039 ++ (block040 ++ (block041 ++ (block042 ++ (block043 ++ (block044 ++ (block045 ++ (block046 ++ block047)))))))))))))))))))))))
theorem group01_valid : ∀ r∈group01,r.valid := appendValid block024_valid (appendValid block025_valid (appendValid block026_valid (appendValid block027_valid (appendValid block028_valid (appendValid block029_valid (appendValid block030_valid (appendValid block031_valid (appendValid block032_valid (appendValid block033_valid (appendValid block034_valid (appendValid block035_valid (appendValid block036_valid (appendValid block037_valid (appendValid block038_valid (appendValid block039_valid (appendValid block040_valid (appendValid block041_valid (appendValid block042_valid (appendValid block043_valid (appendValid block044_valid (appendValid block045_valid (appendValid block046_valid (block047_valid)))))))))))))))))))))))



theorem seed048_valid : seed048.valid := by
  have h : seed048=block047.getLastD seed047 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed047_valid checked047_ordinary
theorem checked048_ordinary : PrefixTicket.check seed048 block048=true := PrefixTicket.fastVectorCheck_implies checked048
theorem block048_valid : ∀ r∈block048,r.valid := PrefixTicket.checked_valid seed048_valid checked048_ordinary

theorem seed049_valid : seed049.valid := by
  have h : seed049=block048.getLastD seed048 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed048_valid checked048_ordinary
theorem checked049_ordinary : PrefixTicket.check seed049 block049=true := PrefixTicket.fastVectorCheck_implies checked049
theorem block049_valid : ∀ r∈block049,r.valid := PrefixTicket.checked_valid seed049_valid checked049_ordinary

theorem seed050_valid : seed050.valid := by
  have h : seed050=block049.getLastD seed049 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed049_valid checked049_ordinary
theorem checked050_ordinary : PrefixTicket.check seed050 block050=true := PrefixTicket.fastVectorCheck_implies checked050
theorem block050_valid : ∀ r∈block050,r.valid := PrefixTicket.checked_valid seed050_valid checked050_ordinary

theorem seed051_valid : seed051.valid := by
  have h : seed051=block050.getLastD seed050 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed050_valid checked050_ordinary
theorem checked051_ordinary : PrefixTicket.check seed051 block051=true := PrefixTicket.fastVectorCheck_implies checked051
theorem block051_valid : ∀ r∈block051,r.valid := PrefixTicket.checked_valid seed051_valid checked051_ordinary

theorem seed052_valid : seed052.valid := by
  have h : seed052=block051.getLastD seed051 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed051_valid checked051_ordinary
theorem checked052_ordinary : PrefixTicket.check seed052 block052=true := PrefixTicket.fastVectorCheck_implies checked052
theorem block052_valid : ∀ r∈block052,r.valid := PrefixTicket.checked_valid seed052_valid checked052_ordinary

theorem seed053_valid : seed053.valid := by
  have h : seed053=block052.getLastD seed052 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed052_valid checked052_ordinary
theorem checked053_ordinary : PrefixTicket.check seed053 block053=true := PrefixTicket.fastVectorCheck_implies checked053
theorem block053_valid : ∀ r∈block053,r.valid := PrefixTicket.checked_valid seed053_valid checked053_ordinary

theorem seed054_valid : seed054.valid := by
  have h : seed054=block053.getLastD seed053 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed053_valid checked053_ordinary
theorem checked054_ordinary : PrefixTicket.check seed054 block054=true := PrefixTicket.fastVectorCheck_implies checked054
theorem block054_valid : ∀ r∈block054,r.valid := PrefixTicket.checked_valid seed054_valid checked054_ordinary

theorem seed055_valid : seed055.valid := by
  have h : seed055=block054.getLastD seed054 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed054_valid checked054_ordinary
theorem checked055_ordinary : PrefixTicket.check seed055 block055=true := PrefixTicket.fastVectorCheck_implies checked055
theorem block055_valid : ∀ r∈block055,r.valid := PrefixTicket.checked_valid seed055_valid checked055_ordinary

theorem seed056_valid : seed056.valid := by
  have h : seed056=block055.getLastD seed055 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed055_valid checked055_ordinary
theorem checked056_ordinary : PrefixTicket.check seed056 block056=true := PrefixTicket.fastVectorCheck_implies checked056
theorem block056_valid : ∀ r∈block056,r.valid := PrefixTicket.checked_valid seed056_valid checked056_ordinary

theorem seed057_valid : seed057.valid := by
  have h : seed057=block056.getLastD seed056 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed056_valid checked056_ordinary
theorem checked057_ordinary : PrefixTicket.check seed057 block057=true := PrefixTicket.fastVectorCheck_implies checked057
theorem block057_valid : ∀ r∈block057,r.valid := PrefixTicket.checked_valid seed057_valid checked057_ordinary

theorem seed058_valid : seed058.valid := by
  have h : seed058=block057.getLastD seed057 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed057_valid checked057_ordinary
theorem checked058_ordinary : PrefixTicket.check seed058 block058=true := PrefixTicket.fastVectorCheck_implies checked058
theorem block058_valid : ∀ r∈block058,r.valid := PrefixTicket.checked_valid seed058_valid checked058_ordinary

theorem seed059_valid : seed059.valid := by
  have h : seed059=block058.getLastD seed058 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed058_valid checked058_ordinary
theorem checked059_ordinary : PrefixTicket.check seed059 block059=true := PrefixTicket.fastVectorCheck_implies checked059
theorem block059_valid : ∀ r∈block059,r.valid := PrefixTicket.checked_valid seed059_valid checked059_ordinary

theorem seed060_valid : seed060.valid := by
  have h : seed060=block059.getLastD seed059 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed059_valid checked059_ordinary
theorem checked060_ordinary : PrefixTicket.check seed060 block060=true := PrefixTicket.fastVectorCheck_implies checked060
theorem block060_valid : ∀ r∈block060,r.valid := PrefixTicket.checked_valid seed060_valid checked060_ordinary

theorem seed061_valid : seed061.valid := by
  have h : seed061=block060.getLastD seed060 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed060_valid checked060_ordinary
theorem checked061_ordinary : PrefixTicket.check seed061 block061=true := PrefixTicket.fastVectorCheck_implies checked061
theorem block061_valid : ∀ r∈block061,r.valid := PrefixTicket.checked_valid seed061_valid checked061_ordinary

theorem seed062_valid : seed062.valid := by
  have h : seed062=block061.getLastD seed061 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed061_valid checked061_ordinary
theorem checked062_ordinary : PrefixTicket.check seed062 block062=true := PrefixTicket.fastVectorCheck_implies checked062
theorem block062_valid : ∀ r∈block062,r.valid := PrefixTicket.checked_valid seed062_valid checked062_ordinary

theorem seed063_valid : seed063.valid := by
  have h : seed063=block062.getLastD seed062 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed062_valid checked062_ordinary
theorem checked063_ordinary : PrefixTicket.check seed063 block063=true := PrefixTicket.fastVectorCheck_implies checked063
theorem block063_valid : ∀ r∈block063,r.valid := PrefixTicket.checked_valid seed063_valid checked063_ordinary

theorem seed064_valid : seed064.valid := by
  have h : seed064=block063.getLastD seed063 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed063_valid checked063_ordinary
theorem checked064_ordinary : PrefixTicket.check seed064 block064=true := PrefixTicket.fastVectorCheck_implies checked064
theorem block064_valid : ∀ r∈block064,r.valid := PrefixTicket.checked_valid seed064_valid checked064_ordinary

theorem seed065_valid : seed065.valid := by
  have h : seed065=block064.getLastD seed064 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed064_valid checked064_ordinary
theorem checked065_ordinary : PrefixTicket.check seed065 block065=true := PrefixTicket.fastVectorCheck_implies checked065
theorem block065_valid : ∀ r∈block065,r.valid := PrefixTicket.checked_valid seed065_valid checked065_ordinary

theorem seed066_valid : seed066.valid := by
  have h : seed066=block065.getLastD seed065 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed065_valid checked065_ordinary
theorem checked066_ordinary : PrefixTicket.check seed066 block066=true := PrefixTicket.fastVectorCheck_implies checked066
theorem block066_valid : ∀ r∈block066,r.valid := PrefixTicket.checked_valid seed066_valid checked066_ordinary

theorem seed067_valid : seed067.valid := by
  have h : seed067=block066.getLastD seed066 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed066_valid checked066_ordinary
theorem checked067_ordinary : PrefixTicket.check seed067 block067=true := PrefixTicket.fastVectorCheck_implies checked067
theorem block067_valid : ∀ r∈block067,r.valid := PrefixTicket.checked_valid seed067_valid checked067_ordinary

theorem seed068_valid : seed068.valid := by
  have h : seed068=block067.getLastD seed067 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed067_valid checked067_ordinary
theorem checked068_ordinary : PrefixTicket.check seed068 block068=true := PrefixTicket.fastVectorCheck_implies checked068
theorem block068_valid : ∀ r∈block068,r.valid := PrefixTicket.checked_valid seed068_valid checked068_ordinary

theorem seed069_valid : seed069.valid := by
  have h : seed069=block068.getLastD seed068 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed068_valid checked068_ordinary
theorem checked069_ordinary : PrefixTicket.check seed069 block069=true := PrefixTicket.fastVectorCheck_implies checked069
theorem block069_valid : ∀ r∈block069,r.valid := PrefixTicket.checked_valid seed069_valid checked069_ordinary

theorem seed070_valid : seed070.valid := by
  have h : seed070=block069.getLastD seed069 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed069_valid checked069_ordinary
theorem checked070_ordinary : PrefixTicket.check seed070 block070=true := PrefixTicket.fastVectorCheck_implies checked070
theorem block070_valid : ∀ r∈block070,r.valid := PrefixTicket.checked_valid seed070_valid checked070_ordinary

theorem seed071_valid : seed071.valid := by
  have h : seed071=block070.getLastD seed070 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed070_valid checked070_ordinary
theorem checked071_ordinary : PrefixTicket.check seed071 block071=true := PrefixTicket.fastVectorCheck_implies checked071
theorem block071_valid : ∀ r∈block071,r.valid := PrefixTicket.checked_valid seed071_valid checked071_ordinary

def group02 : List PrefixTicket := (block048 ++ (block049 ++ (block050 ++ (block051 ++ (block052 ++ (block053 ++ (block054 ++ (block055 ++ (block056 ++ (block057 ++ (block058 ++ (block059 ++ (block060 ++ (block061 ++ (block062 ++ (block063 ++ (block064 ++ (block065 ++ (block066 ++ (block067 ++ (block068 ++ (block069 ++ (block070 ++ block071)))))))))))))))))))))))
theorem group02_valid : ∀ r∈group02,r.valid := appendValid block048_valid (appendValid block049_valid (appendValid block050_valid (appendValid block051_valid (appendValid block052_valid (appendValid block053_valid (appendValid block054_valid (appendValid block055_valid (appendValid block056_valid (appendValid block057_valid (appendValid block058_valid (appendValid block059_valid (appendValid block060_valid (appendValid block061_valid (appendValid block062_valid (appendValid block063_valid (appendValid block064_valid (appendValid block065_valid (appendValid block066_valid (appendValid block067_valid (appendValid block068_valid (appendValid block069_valid (appendValid block070_valid (block071_valid)))))))))))))))))))))))



theorem seed072_valid : seed072.valid := by
  have h : seed072=block071.getLastD seed071 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed071_valid checked071_ordinary
theorem checked072_ordinary : PrefixTicket.check seed072 block072=true := PrefixTicket.fastVectorCheck_implies checked072
theorem block072_valid : ∀ r∈block072,r.valid := PrefixTicket.checked_valid seed072_valid checked072_ordinary

theorem seed073_valid : seed073.valid := by
  have h : seed073=block072.getLastD seed072 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed072_valid checked072_ordinary
theorem checked073_ordinary : PrefixTicket.check seed073 block073=true := PrefixTicket.fastVectorCheck_implies checked073
theorem block073_valid : ∀ r∈block073,r.valid := PrefixTicket.checked_valid seed073_valid checked073_ordinary

theorem seed074_valid : seed074.valid := by
  have h : seed074=block073.getLastD seed073 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed073_valid checked073_ordinary
theorem checked074_ordinary : PrefixTicket.check seed074 block074=true := PrefixTicket.fastVectorCheck_implies checked074
theorem block074_valid : ∀ r∈block074,r.valid := PrefixTicket.checked_valid seed074_valid checked074_ordinary

theorem seed075_valid : seed075.valid := by
  have h : seed075=block074.getLastD seed074 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed074_valid checked074_ordinary
theorem checked075_ordinary : PrefixTicket.check seed075 block075=true := PrefixTicket.fastVectorCheck_implies checked075
theorem block075_valid : ∀ r∈block075,r.valid := PrefixTicket.checked_valid seed075_valid checked075_ordinary

theorem seed076_valid : seed076.valid := by
  have h : seed076=block075.getLastD seed075 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed075_valid checked075_ordinary
theorem checked076_ordinary : PrefixTicket.check seed076 block076=true := PrefixTicket.fastVectorCheck_implies checked076
theorem block076_valid : ∀ r∈block076,r.valid := PrefixTicket.checked_valid seed076_valid checked076_ordinary

theorem seed077_valid : seed077.valid := by
  have h : seed077=block076.getLastD seed076 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed076_valid checked076_ordinary
theorem checked077_ordinary : PrefixTicket.check seed077 block077=true := PrefixTicket.fastVectorCheck_implies checked077
theorem block077_valid : ∀ r∈block077,r.valid := PrefixTicket.checked_valid seed077_valid checked077_ordinary

theorem seed078_valid : seed078.valid := by
  have h : seed078=block077.getLastD seed077 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed077_valid checked077_ordinary
theorem checked078_ordinary : PrefixTicket.check seed078 block078=true := PrefixTicket.fastVectorCheck_implies checked078
theorem block078_valid : ∀ r∈block078,r.valid := PrefixTicket.checked_valid seed078_valid checked078_ordinary

theorem seed079_valid : seed079.valid := by
  have h : seed079=block078.getLastD seed078 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed078_valid checked078_ordinary
theorem checked079_ordinary : PrefixTicket.check seed079 block079=true := PrefixTicket.fastVectorCheck_implies checked079
theorem block079_valid : ∀ r∈block079,r.valid := PrefixTicket.checked_valid seed079_valid checked079_ordinary

theorem seed080_valid : seed080.valid := by
  have h : seed080=block079.getLastD seed079 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed079_valid checked079_ordinary
theorem checked080_ordinary : PrefixTicket.check seed080 block080=true := PrefixTicket.fastVectorCheck_implies checked080
theorem block080_valid : ∀ r∈block080,r.valid := PrefixTicket.checked_valid seed080_valid checked080_ordinary

theorem seed081_valid : seed081.valid := by
  have h : seed081=block080.getLastD seed080 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed080_valid checked080_ordinary
theorem checked081_ordinary : PrefixTicket.check seed081 block081=true := PrefixTicket.fastVectorCheck_implies checked081
theorem block081_valid : ∀ r∈block081,r.valid := PrefixTicket.checked_valid seed081_valid checked081_ordinary

theorem seed082_valid : seed082.valid := by
  have h : seed082=block081.getLastD seed081 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed081_valid checked081_ordinary
theorem checked082_ordinary : PrefixTicket.check seed082 block082=true := PrefixTicket.fastVectorCheck_implies checked082
theorem block082_valid : ∀ r∈block082,r.valid := PrefixTicket.checked_valid seed082_valid checked082_ordinary

theorem seed083_valid : seed083.valid := by
  have h : seed083=block082.getLastD seed082 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed082_valid checked082_ordinary
theorem checked083_ordinary : PrefixTicket.check seed083 block083=true := PrefixTicket.fastVectorCheck_implies checked083
theorem block083_valid : ∀ r∈block083,r.valid := PrefixTicket.checked_valid seed083_valid checked083_ordinary

theorem seed084_valid : seed084.valid := by
  have h : seed084=block083.getLastD seed083 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed083_valid checked083_ordinary
theorem checked084_ordinary : PrefixTicket.check seed084 block084=true := PrefixTicket.fastVectorCheck_implies checked084
theorem block084_valid : ∀ r∈block084,r.valid := PrefixTicket.checked_valid seed084_valid checked084_ordinary

theorem seed085_valid : seed085.valid := by
  have h : seed085=block084.getLastD seed084 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed084_valid checked084_ordinary
theorem checked085_ordinary : PrefixTicket.check seed085 block085=true := PrefixTicket.fastVectorCheck_implies checked085
theorem block085_valid : ∀ r∈block085,r.valid := PrefixTicket.checked_valid seed085_valid checked085_ordinary

theorem seed086_valid : seed086.valid := by
  have h : seed086=block085.getLastD seed085 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed085_valid checked085_ordinary
theorem checked086_ordinary : PrefixTicket.check seed086 block086=true := PrefixTicket.fastVectorCheck_implies checked086
theorem block086_valid : ∀ r∈block086,r.valid := PrefixTicket.checked_valid seed086_valid checked086_ordinary

theorem seed087_valid : seed087.valid := by
  have h : seed087=block086.getLastD seed086 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed086_valid checked086_ordinary
theorem checked087_ordinary : PrefixTicket.check seed087 block087=true := PrefixTicket.fastVectorCheck_implies checked087
theorem block087_valid : ∀ r∈block087,r.valid := PrefixTicket.checked_valid seed087_valid checked087_ordinary

theorem seed088_valid : seed088.valid := by
  have h : seed088=block087.getLastD seed087 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed087_valid checked087_ordinary
theorem checked088_ordinary : PrefixTicket.check seed088 block088=true := PrefixTicket.fastVectorCheck_implies checked088
theorem block088_valid : ∀ r∈block088,r.valid := PrefixTicket.checked_valid seed088_valid checked088_ordinary

theorem seed089_valid : seed089.valid := by
  have h : seed089=block088.getLastD seed088 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed088_valid checked088_ordinary
theorem checked089_ordinary : PrefixTicket.check seed089 block089=true := PrefixTicket.fastVectorCheck_implies checked089
theorem block089_valid : ∀ r∈block089,r.valid := PrefixTicket.checked_valid seed089_valid checked089_ordinary

theorem seed090_valid : seed090.valid := by
  have h : seed090=block089.getLastD seed089 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed089_valid checked089_ordinary
theorem checked090_ordinary : PrefixTicket.check seed090 block090=true := PrefixTicket.fastVectorCheck_implies checked090
theorem block090_valid : ∀ r∈block090,r.valid := PrefixTicket.checked_valid seed090_valid checked090_ordinary

theorem seed091_valid : seed091.valid := by
  have h : seed091=block090.getLastD seed090 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed090_valid checked090_ordinary
theorem checked091_ordinary : PrefixTicket.check seed091 block091=true := PrefixTicket.fastVectorCheck_implies checked091
theorem block091_valid : ∀ r∈block091,r.valid := PrefixTicket.checked_valid seed091_valid checked091_ordinary

theorem seed092_valid : seed092.valid := by
  have h : seed092=block091.getLastD seed091 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed091_valid checked091_ordinary
theorem checked092_ordinary : PrefixTicket.check seed092 block092=true := PrefixTicket.fastVectorCheck_implies checked092
theorem block092_valid : ∀ r∈block092,r.valid := PrefixTicket.checked_valid seed092_valid checked092_ordinary

theorem seed093_valid : seed093.valid := by
  have h : seed093=block092.getLastD seed092 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed092_valid checked092_ordinary
theorem checked093_ordinary : PrefixTicket.check seed093 block093=true := PrefixTicket.fastVectorCheck_implies checked093
theorem block093_valid : ∀ r∈block093,r.valid := PrefixTicket.checked_valid seed093_valid checked093_ordinary

theorem seed094_valid : seed094.valid := by
  have h : seed094=block093.getLastD seed093 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed093_valid checked093_ordinary
theorem checked094_ordinary : PrefixTicket.check seed094 block094=true := PrefixTicket.fastVectorCheck_implies checked094
theorem block094_valid : ∀ r∈block094,r.valid := PrefixTicket.checked_valid seed094_valid checked094_ordinary

theorem seed095_valid : seed095.valid := by
  have h : seed095=block094.getLastD seed094 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed094_valid checked094_ordinary
theorem checked095_ordinary : PrefixTicket.check seed095 block095=true := PrefixTicket.fastVectorCheck_implies checked095
theorem block095_valid : ∀ r∈block095,r.valid := PrefixTicket.checked_valid seed095_valid checked095_ordinary

def group03 : List PrefixTicket := (block072 ++ (block073 ++ (block074 ++ (block075 ++ (block076 ++ (block077 ++ (block078 ++ (block079 ++ (block080 ++ (block081 ++ (block082 ++ (block083 ++ (block084 ++ (block085 ++ (block086 ++ (block087 ++ (block088 ++ (block089 ++ (block090 ++ (block091 ++ (block092 ++ (block093 ++ (block094 ++ block095)))))))))))))))))))))))
theorem group03_valid : ∀ r∈group03,r.valid := appendValid block072_valid (appendValid block073_valid (appendValid block074_valid (appendValid block075_valid (appendValid block076_valid (appendValid block077_valid (appendValid block078_valid (appendValid block079_valid (appendValid block080_valid (appendValid block081_valid (appendValid block082_valid (appendValid block083_valid (appendValid block084_valid (appendValid block085_valid (appendValid block086_valid (appendValid block087_valid (appendValid block088_valid (appendValid block089_valid (appendValid block090_valid (appendValid block091_valid (appendValid block092_valid (appendValid block093_valid (appendValid block094_valid (block095_valid)))))))))))))))))))))))



theorem seed096_valid : seed096.valid := by
  have h : seed096=block095.getLastD seed095 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed095_valid checked095_ordinary
theorem checked096_ordinary : PrefixTicket.check seed096 block096=true := PrefixTicket.fastVectorCheck_implies checked096
theorem block096_valid : ∀ r∈block096,r.valid := PrefixTicket.checked_valid seed096_valid checked096_ordinary

theorem seed097_valid : seed097.valid := by
  have h : seed097=block096.getLastD seed096 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed096_valid checked096_ordinary
theorem checked097_ordinary : PrefixTicket.check seed097 block097=true := PrefixTicket.fastVectorCheck_implies checked097
theorem block097_valid : ∀ r∈block097,r.valid := PrefixTicket.checked_valid seed097_valid checked097_ordinary

theorem seed098_valid : seed098.valid := by
  have h : seed098=block097.getLastD seed097 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed097_valid checked097_ordinary
theorem checked098_ordinary : PrefixTicket.check seed098 block098=true := PrefixTicket.fastVectorCheck_implies checked098
theorem block098_valid : ∀ r∈block098,r.valid := PrefixTicket.checked_valid seed098_valid checked098_ordinary

theorem seed099_valid : seed099.valid := by
  have h : seed099=block098.getLastD seed098 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed098_valid checked098_ordinary
theorem checked099_ordinary : PrefixTicket.check seed099 block099=true := PrefixTicket.fastVectorCheck_implies checked099
theorem block099_valid : ∀ r∈block099,r.valid := PrefixTicket.checked_valid seed099_valid checked099_ordinary

theorem seed100_valid : seed100.valid := by
  have h : seed100=block099.getLastD seed099 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed099_valid checked099_ordinary
theorem checked100_ordinary : PrefixTicket.check seed100 block100=true := PrefixTicket.fastVectorCheck_implies checked100
theorem block100_valid : ∀ r∈block100,r.valid := PrefixTicket.checked_valid seed100_valid checked100_ordinary

theorem seed101_valid : seed101.valid := by
  have h : seed101=block100.getLastD seed100 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed100_valid checked100_ordinary
theorem checked101_ordinary : PrefixTicket.check seed101 block101=true := PrefixTicket.fastVectorCheck_implies checked101
theorem block101_valid : ∀ r∈block101,r.valid := PrefixTicket.checked_valid seed101_valid checked101_ordinary

theorem seed102_valid : seed102.valid := by
  have h : seed102=block101.getLastD seed101 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed101_valid checked101_ordinary
theorem checked102_ordinary : PrefixTicket.check seed102 block102=true := PrefixTicket.fastVectorCheck_implies checked102
theorem block102_valid : ∀ r∈block102,r.valid := PrefixTicket.checked_valid seed102_valid checked102_ordinary

theorem seed103_valid : seed103.valid := by
  have h : seed103=block102.getLastD seed102 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed102_valid checked102_ordinary
theorem checked103_ordinary : PrefixTicket.check seed103 block103=true := PrefixTicket.fastVectorCheck_implies checked103
theorem block103_valid : ∀ r∈block103,r.valid := PrefixTicket.checked_valid seed103_valid checked103_ordinary

theorem seed104_valid : seed104.valid := by
  have h : seed104=block103.getLastD seed103 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed103_valid checked103_ordinary
theorem checked104_ordinary : PrefixTicket.check seed104 block104=true := PrefixTicket.fastVectorCheck_implies checked104
theorem block104_valid : ∀ r∈block104,r.valid := PrefixTicket.checked_valid seed104_valid checked104_ordinary

theorem seed105_valid : seed105.valid := by
  have h : seed105=block104.getLastD seed104 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed104_valid checked104_ordinary
theorem checked105_ordinary : PrefixTicket.check seed105 block105=true := PrefixTicket.fastVectorCheck_implies checked105
theorem block105_valid : ∀ r∈block105,r.valid := PrefixTicket.checked_valid seed105_valid checked105_ordinary

theorem seed106_valid : seed106.valid := by
  have h : seed106=block105.getLastD seed105 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed105_valid checked105_ordinary
theorem checked106_ordinary : PrefixTicket.check seed106 block106=true := PrefixTicket.fastVectorCheck_implies checked106
theorem block106_valid : ∀ r∈block106,r.valid := PrefixTicket.checked_valid seed106_valid checked106_ordinary

theorem seed107_valid : seed107.valid := by
  have h : seed107=block106.getLastD seed106 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed106_valid checked106_ordinary
theorem checked107_ordinary : PrefixTicket.check seed107 block107=true := PrefixTicket.fastVectorCheck_implies checked107
theorem block107_valid : ∀ r∈block107,r.valid := PrefixTicket.checked_valid seed107_valid checked107_ordinary

theorem seed108_valid : seed108.valid := by
  have h : seed108=block107.getLastD seed107 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed107_valid checked107_ordinary
theorem checked108_ordinary : PrefixTicket.check seed108 block108=true := PrefixTicket.fastVectorCheck_implies checked108
theorem block108_valid : ∀ r∈block108,r.valid := PrefixTicket.checked_valid seed108_valid checked108_ordinary

theorem seed109_valid : seed109.valid := by
  have h : seed109=block108.getLastD seed108 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed108_valid checked108_ordinary
theorem checked109_ordinary : PrefixTicket.check seed109 block109=true := PrefixTicket.fastVectorCheck_implies checked109
theorem block109_valid : ∀ r∈block109,r.valid := PrefixTicket.checked_valid seed109_valid checked109_ordinary

theorem seed110_valid : seed110.valid := by
  have h : seed110=block109.getLastD seed109 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed109_valid checked109_ordinary
theorem checked110_ordinary : PrefixTicket.check seed110 block110=true := PrefixTicket.fastVectorCheck_implies checked110
theorem block110_valid : ∀ r∈block110,r.valid := PrefixTicket.checked_valid seed110_valid checked110_ordinary

theorem seed111_valid : seed111.valid := by
  have h : seed111=block110.getLastD seed110 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed110_valid checked110_ordinary
theorem checked111_ordinary : PrefixTicket.check seed111 block111=true := PrefixTicket.fastVectorCheck_implies checked111
theorem block111_valid : ∀ r∈block111,r.valid := PrefixTicket.checked_valid seed111_valid checked111_ordinary

theorem seed112_valid : seed112.valid := by
  have h : seed112=block111.getLastD seed111 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed111_valid checked111_ordinary
theorem checked112_ordinary : PrefixTicket.check seed112 block112=true := PrefixTicket.fastVectorCheck_implies checked112
theorem block112_valid : ∀ r∈block112,r.valid := PrefixTicket.checked_valid seed112_valid checked112_ordinary

theorem seed113_valid : seed113.valid := by
  have h : seed113=block112.getLastD seed112 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed112_valid checked112_ordinary
theorem checked113_ordinary : PrefixTicket.check seed113 block113=true := PrefixTicket.fastVectorCheck_implies checked113
theorem block113_valid : ∀ r∈block113,r.valid := PrefixTicket.checked_valid seed113_valid checked113_ordinary

theorem seed114_valid : seed114.valid := by
  have h : seed114=block113.getLastD seed113 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed113_valid checked113_ordinary
theorem checked114_ordinary : PrefixTicket.check seed114 block114=true := PrefixTicket.fastVectorCheck_implies checked114
theorem block114_valid : ∀ r∈block114,r.valid := PrefixTicket.checked_valid seed114_valid checked114_ordinary

theorem seed115_valid : seed115.valid := by
  have h : seed115=block114.getLastD seed114 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed114_valid checked114_ordinary
theorem checked115_ordinary : PrefixTicket.check seed115 block115=true := PrefixTicket.fastVectorCheck_implies checked115
theorem block115_valid : ∀ r∈block115,r.valid := PrefixTicket.checked_valid seed115_valid checked115_ordinary

theorem seed116_valid : seed116.valid := by
  have h : seed116=block115.getLastD seed115 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed115_valid checked115_ordinary
theorem checked116_ordinary : PrefixTicket.check seed116 block116=true := PrefixTicket.fastVectorCheck_implies checked116
theorem block116_valid : ∀ r∈block116,r.valid := PrefixTicket.checked_valid seed116_valid checked116_ordinary

theorem seed117_valid : seed117.valid := by
  have h : seed117=block116.getLastD seed116 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed116_valid checked116_ordinary
theorem checked117_ordinary : PrefixTicket.check seed117 block117=true := PrefixTicket.fastVectorCheck_implies checked117
theorem block117_valid : ∀ r∈block117,r.valid := PrefixTicket.checked_valid seed117_valid checked117_ordinary

theorem seed118_valid : seed118.valid := by
  have h : seed118=block117.getLastD seed117 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed117_valid checked117_ordinary
theorem checked118_ordinary : PrefixTicket.check seed118 block118=true := PrefixTicket.fastVectorCheck_implies checked118
theorem block118_valid : ∀ r∈block118,r.valid := PrefixTicket.checked_valid seed118_valid checked118_ordinary

theorem seed119_valid : seed119.valid := by
  have h : seed119=block118.getLastD seed118 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed118_valid checked118_ordinary
theorem checked119_ordinary : PrefixTicket.check seed119 block119=true := PrefixTicket.fastVectorCheck_implies checked119
theorem block119_valid : ∀ r∈block119,r.valid := PrefixTicket.checked_valid seed119_valid checked119_ordinary

def group04 : List PrefixTicket := (block096 ++ (block097 ++ (block098 ++ (block099 ++ (block100 ++ (block101 ++ (block102 ++ (block103 ++ (block104 ++ (block105 ++ (block106 ++ (block107 ++ (block108 ++ (block109 ++ (block110 ++ (block111 ++ (block112 ++ (block113 ++ (block114 ++ (block115 ++ (block116 ++ (block117 ++ (block118 ++ block119)))))))))))))))))))))))
theorem group04_valid : ∀ r∈group04,r.valid := appendValid block096_valid (appendValid block097_valid (appendValid block098_valid (appendValid block099_valid (appendValid block100_valid (appendValid block101_valid (appendValid block102_valid (appendValid block103_valid (appendValid block104_valid (appendValid block105_valid (appendValid block106_valid (appendValid block107_valid (appendValid block108_valid (appendValid block109_valid (appendValid block110_valid (appendValid block111_valid (appendValid block112_valid (appendValid block113_valid (appendValid block114_valid (appendValid block115_valid (appendValid block116_valid (appendValid block117_valid (appendValid block118_valid (block119_valid)))))))))))))))))))))))



theorem seed120_valid : seed120.valid := by
  have h : seed120=block119.getLastD seed119 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed119_valid checked119_ordinary
theorem checked120_ordinary : PrefixTicket.check seed120 block120=true := PrefixTicket.fastVectorCheck_implies checked120
theorem block120_valid : ∀ r∈block120,r.valid := PrefixTicket.checked_valid seed120_valid checked120_ordinary

theorem seed121_valid : seed121.valid := by
  have h : seed121=block120.getLastD seed120 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed120_valid checked120_ordinary
theorem checked121_ordinary : PrefixTicket.check seed121 block121=true := PrefixTicket.fastVectorCheck_implies checked121
theorem block121_valid : ∀ r∈block121,r.valid := PrefixTicket.checked_valid seed121_valid checked121_ordinary

theorem seed122_valid : seed122.valid := by
  have h : seed122=block121.getLastD seed121 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed121_valid checked121_ordinary
theorem checked122_ordinary : PrefixTicket.check seed122 block122=true := PrefixTicket.fastVectorCheck_implies checked122
theorem block122_valid : ∀ r∈block122,r.valid := PrefixTicket.checked_valid seed122_valid checked122_ordinary

theorem seed123_valid : seed123.valid := by
  have h : seed123=block122.getLastD seed122 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed122_valid checked122_ordinary
theorem checked123_ordinary : PrefixTicket.check seed123 block123=true := PrefixTicket.fastVectorCheck_implies checked123
theorem block123_valid : ∀ r∈block123,r.valid := PrefixTicket.checked_valid seed123_valid checked123_ordinary

theorem seed124_valid : seed124.valid := by
  have h : seed124=block123.getLastD seed123 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed123_valid checked123_ordinary
theorem checked124_ordinary : PrefixTicket.check seed124 block124=true := PrefixTicket.fastVectorCheck_implies checked124
theorem block124_valid : ∀ r∈block124,r.valid := PrefixTicket.checked_valid seed124_valid checked124_ordinary

theorem seed125_valid : seed125.valid := by
  have h : seed125=block124.getLastD seed124 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed124_valid checked124_ordinary
theorem checked125_ordinary : PrefixTicket.check seed125 block125=true := PrefixTicket.fastVectorCheck_implies checked125
theorem block125_valid : ∀ r∈block125,r.valid := PrefixTicket.checked_valid seed125_valid checked125_ordinary

theorem seed126_valid : seed126.valid := by
  have h : seed126=block125.getLastD seed125 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed125_valid checked125_ordinary
theorem checked126_ordinary : PrefixTicket.check seed126 block126=true := PrefixTicket.fastVectorCheck_implies checked126
theorem block126_valid : ∀ r∈block126,r.valid := PrefixTicket.checked_valid seed126_valid checked126_ordinary

theorem seed127_valid : seed127.valid := by
  have h : seed127=block126.getLastD seed126 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed126_valid checked126_ordinary
theorem checked127_ordinary : PrefixTicket.check seed127 block127=true := PrefixTicket.fastVectorCheck_implies checked127
theorem block127_valid : ∀ r∈block127,r.valid := PrefixTicket.checked_valid seed127_valid checked127_ordinary

theorem seed128_valid : seed128.valid := by
  have h : seed128=block127.getLastD seed127 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed127_valid checked127_ordinary
theorem checked128_ordinary : PrefixTicket.check seed128 block128=true := PrefixTicket.fastVectorCheck_implies checked128
theorem block128_valid : ∀ r∈block128,r.valid := PrefixTicket.checked_valid seed128_valid checked128_ordinary

theorem seed129_valid : seed129.valid := by
  have h : seed129=block128.getLastD seed128 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed128_valid checked128_ordinary
theorem checked129_ordinary : PrefixTicket.check seed129 block129=true := PrefixTicket.fastVectorCheck_implies checked129
theorem block129_valid : ∀ r∈block129,r.valid := PrefixTicket.checked_valid seed129_valid checked129_ordinary

theorem seed130_valid : seed130.valid := by
  have h : seed130=block129.getLastD seed129 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed129_valid checked129_ordinary
theorem checked130_ordinary : PrefixTicket.check seed130 block130=true := PrefixTicket.fastVectorCheck_implies checked130
theorem block130_valid : ∀ r∈block130,r.valid := PrefixTicket.checked_valid seed130_valid checked130_ordinary

theorem seed131_valid : seed131.valid := by
  have h : seed131=block130.getLastD seed130 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed130_valid checked130_ordinary
theorem checked131_ordinary : PrefixTicket.check seed131 block131=true := PrefixTicket.fastVectorCheck_implies checked131
theorem block131_valid : ∀ r∈block131,r.valid := PrefixTicket.checked_valid seed131_valid checked131_ordinary

theorem seed132_valid : seed132.valid := by
  have h : seed132=block131.getLastD seed131 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed131_valid checked131_ordinary
theorem checked132_ordinary : PrefixTicket.check seed132 block132=true := PrefixTicket.fastVectorCheck_implies checked132
theorem block132_valid : ∀ r∈block132,r.valid := PrefixTicket.checked_valid seed132_valid checked132_ordinary

theorem seed133_valid : seed133.valid := by
  have h : seed133=block132.getLastD seed132 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed132_valid checked132_ordinary
theorem checked133_ordinary : PrefixTicket.check seed133 block133=true := PrefixTicket.fastVectorCheck_implies checked133
theorem block133_valid : ∀ r∈block133,r.valid := PrefixTicket.checked_valid seed133_valid checked133_ordinary

theorem seed134_valid : seed134.valid := by
  have h : seed134=block133.getLastD seed133 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed133_valid checked133_ordinary
theorem checked134_ordinary : PrefixTicket.check seed134 block134=true := PrefixTicket.fastVectorCheck_implies checked134
theorem block134_valid : ∀ r∈block134,r.valid := PrefixTicket.checked_valid seed134_valid checked134_ordinary

theorem seed135_valid : seed135.valid := by
  have h : seed135=block134.getLastD seed134 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed134_valid checked134_ordinary
theorem checked135_ordinary : PrefixTicket.check seed135 block135=true := PrefixTicket.fastVectorCheck_implies checked135
theorem block135_valid : ∀ r∈block135,r.valid := PrefixTicket.checked_valid seed135_valid checked135_ordinary

theorem seed136_valid : seed136.valid := by
  have h : seed136=block135.getLastD seed135 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed135_valid checked135_ordinary
theorem checked136_ordinary : PrefixTicket.check seed136 block136=true := PrefixTicket.fastVectorCheck_implies checked136
theorem block136_valid : ∀ r∈block136,r.valid := PrefixTicket.checked_valid seed136_valid checked136_ordinary

theorem seed137_valid : seed137.valid := by
  have h : seed137=block136.getLastD seed136 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed136_valid checked136_ordinary
theorem checked137_ordinary : PrefixTicket.check seed137 block137=true := PrefixTicket.fastVectorCheck_implies checked137
theorem block137_valid : ∀ r∈block137,r.valid := PrefixTicket.checked_valid seed137_valid checked137_ordinary

theorem seed138_valid : seed138.valid := by
  have h : seed138=block137.getLastD seed137 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed137_valid checked137_ordinary
theorem checked138_ordinary : PrefixTicket.check seed138 block138=true := PrefixTicket.fastVectorCheck_implies checked138
theorem block138_valid : ∀ r∈block138,r.valid := PrefixTicket.checked_valid seed138_valid checked138_ordinary

theorem seed139_valid : seed139.valid := by
  have h : seed139=block138.getLastD seed138 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed138_valid checked138_ordinary
theorem checked139_ordinary : PrefixTicket.check seed139 block139=true := PrefixTicket.fastVectorCheck_implies checked139
theorem block139_valid : ∀ r∈block139,r.valid := PrefixTicket.checked_valid seed139_valid checked139_ordinary

theorem seed140_valid : seed140.valid := by
  have h : seed140=block139.getLastD seed139 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed139_valid checked139_ordinary
theorem checked140_ordinary : PrefixTicket.check seed140 block140=true := PrefixTicket.fastVectorCheck_implies checked140
theorem block140_valid : ∀ r∈block140,r.valid := PrefixTicket.checked_valid seed140_valid checked140_ordinary

theorem seed141_valid : seed141.valid := by
  have h : seed141=block140.getLastD seed140 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed140_valid checked140_ordinary
theorem checked141_ordinary : PrefixTicket.check seed141 block141=true := PrefixTicket.fastVectorCheck_implies checked141
theorem block141_valid : ∀ r∈block141,r.valid := PrefixTicket.checked_valid seed141_valid checked141_ordinary

theorem seed142_valid : seed142.valid := by
  have h : seed142=block141.getLastD seed141 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed141_valid checked141_ordinary
theorem checked142_ordinary : PrefixTicket.check seed142 block142=true := PrefixTicket.fastVectorCheck_implies checked142
theorem block142_valid : ∀ r∈block142,r.valid := PrefixTicket.checked_valid seed142_valid checked142_ordinary

theorem seed143_valid : seed143.valid := by
  have h : seed143=block142.getLastD seed142 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed142_valid checked142_ordinary
theorem checked143_ordinary : PrefixTicket.check seed143 block143=true := PrefixTicket.fastVectorCheck_implies checked143
theorem block143_valid : ∀ r∈block143,r.valid := PrefixTicket.checked_valid seed143_valid checked143_ordinary

def group05 : List PrefixTicket := (block120 ++ (block121 ++ (block122 ++ (block123 ++ (block124 ++ (block125 ++ (block126 ++ (block127 ++ (block128 ++ (block129 ++ (block130 ++ (block131 ++ (block132 ++ (block133 ++ (block134 ++ (block135 ++ (block136 ++ (block137 ++ (block138 ++ (block139 ++ (block140 ++ (block141 ++ (block142 ++ block143)))))))))))))))))))))))
theorem group05_valid : ∀ r∈group05,r.valid := appendValid block120_valid (appendValid block121_valid (appendValid block122_valid (appendValid block123_valid (appendValid block124_valid (appendValid block125_valid (appendValid block126_valid (appendValid block127_valid (appendValid block128_valid (appendValid block129_valid (appendValid block130_valid (appendValid block131_valid (appendValid block132_valid (appendValid block133_valid (appendValid block134_valid (appendValid block135_valid (appendValid block136_valid (appendValid block137_valid (appendValid block138_valid (appendValid block139_valid (appendValid block140_valid (appendValid block141_valid (appendValid block142_valid (block143_valid)))))))))))))))))))))))



theorem seed144_valid : seed144.valid := by
  have h : seed144=block143.getLastD seed143 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed143_valid checked143_ordinary
theorem checked144_ordinary : PrefixTicket.check seed144 block144=true := PrefixTicket.fastVectorCheck_implies checked144
theorem block144_valid : ∀ r∈block144,r.valid := PrefixTicket.checked_valid seed144_valid checked144_ordinary

theorem seed145_valid : seed145.valid := by
  have h : seed145=block144.getLastD seed144 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed144_valid checked144_ordinary
theorem checked145_ordinary : PrefixTicket.check seed145 block145=true := PrefixTicket.fastVectorCheck_implies checked145
theorem block145_valid : ∀ r∈block145,r.valid := PrefixTicket.checked_valid seed145_valid checked145_ordinary

theorem seed146_valid : seed146.valid := by
  have h : seed146=block145.getLastD seed145 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed145_valid checked145_ordinary
theorem checked146_ordinary : PrefixTicket.check seed146 block146=true := PrefixTicket.fastVectorCheck_implies checked146
theorem block146_valid : ∀ r∈block146,r.valid := PrefixTicket.checked_valid seed146_valid checked146_ordinary

theorem seed147_valid : seed147.valid := by
  have h : seed147=block146.getLastD seed146 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed146_valid checked146_ordinary
theorem checked147_ordinary : PrefixTicket.check seed147 block147=true := PrefixTicket.fastVectorCheck_implies checked147
theorem block147_valid : ∀ r∈block147,r.valid := PrefixTicket.checked_valid seed147_valid checked147_ordinary

theorem seed148_valid : seed148.valid := by
  have h : seed148=block147.getLastD seed147 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed147_valid checked147_ordinary
theorem checked148_ordinary : PrefixTicket.check seed148 block148=true := PrefixTicket.fastVectorCheck_implies checked148
theorem block148_valid : ∀ r∈block148,r.valid := PrefixTicket.checked_valid seed148_valid checked148_ordinary

theorem seed149_valid : seed149.valid := by
  have h : seed149=block148.getLastD seed148 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed148_valid checked148_ordinary
theorem checked149_ordinary : PrefixTicket.check seed149 block149=true := PrefixTicket.fastVectorCheck_implies checked149
theorem block149_valid : ∀ r∈block149,r.valid := PrefixTicket.checked_valid seed149_valid checked149_ordinary

theorem seed150_valid : seed150.valid := by
  have h : seed150=block149.getLastD seed149 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed149_valid checked149_ordinary
theorem checked150_ordinary : PrefixTicket.check seed150 block150=true := PrefixTicket.fastVectorCheck_implies checked150
theorem block150_valid : ∀ r∈block150,r.valid := PrefixTicket.checked_valid seed150_valid checked150_ordinary

theorem seed151_valid : seed151.valid := by
  have h : seed151=block150.getLastD seed150 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed150_valid checked150_ordinary
theorem checked151_ordinary : PrefixTicket.check seed151 block151=true := PrefixTicket.fastVectorCheck_implies checked151
theorem block151_valid : ∀ r∈block151,r.valid := PrefixTicket.checked_valid seed151_valid checked151_ordinary

theorem seed152_valid : seed152.valid := by
  have h : seed152=block151.getLastD seed151 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed151_valid checked151_ordinary
theorem checked152_ordinary : PrefixTicket.check seed152 block152=true := PrefixTicket.fastVectorCheck_implies checked152
theorem block152_valid : ∀ r∈block152,r.valid := PrefixTicket.checked_valid seed152_valid checked152_ordinary

theorem seed153_valid : seed153.valid := by
  have h : seed153=block152.getLastD seed152 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed152_valid checked152_ordinary
theorem checked153_ordinary : PrefixTicket.check seed153 block153=true := PrefixTicket.fastVectorCheck_implies checked153
theorem block153_valid : ∀ r∈block153,r.valid := PrefixTicket.checked_valid seed153_valid checked153_ordinary

theorem seed154_valid : seed154.valid := by
  have h : seed154=block153.getLastD seed153 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed153_valid checked153_ordinary
theorem checked154_ordinary : PrefixTicket.check seed154 block154=true := PrefixTicket.fastVectorCheck_implies checked154
theorem block154_valid : ∀ r∈block154,r.valid := PrefixTicket.checked_valid seed154_valid checked154_ordinary

theorem seed155_valid : seed155.valid := by
  have h : seed155=block154.getLastD seed154 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed154_valid checked154_ordinary
theorem checked155_ordinary : PrefixTicket.check seed155 block155=true := PrefixTicket.fastVectorCheck_implies checked155
theorem block155_valid : ∀ r∈block155,r.valid := PrefixTicket.checked_valid seed155_valid checked155_ordinary

theorem seed156_valid : seed156.valid := by
  have h : seed156=block155.getLastD seed155 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed155_valid checked155_ordinary
theorem checked156_ordinary : PrefixTicket.check seed156 block156=true := PrefixTicket.fastVectorCheck_implies checked156
theorem block156_valid : ∀ r∈block156,r.valid := PrefixTicket.checked_valid seed156_valid checked156_ordinary

theorem seed157_valid : seed157.valid := by
  have h : seed157=block156.getLastD seed156 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed156_valid checked156_ordinary
theorem checked157_ordinary : PrefixTicket.check seed157 block157=true := PrefixTicket.fastVectorCheck_implies checked157
theorem block157_valid : ∀ r∈block157,r.valid := PrefixTicket.checked_valid seed157_valid checked157_ordinary

theorem seed158_valid : seed158.valid := by
  have h : seed158=block157.getLastD seed157 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed157_valid checked157_ordinary
theorem checked158_ordinary : PrefixTicket.check seed158 block158=true := PrefixTicket.fastVectorCheck_implies checked158
theorem block158_valid : ∀ r∈block158,r.valid := PrefixTicket.checked_valid seed158_valid checked158_ordinary

theorem seed159_valid : seed159.valid := by
  have h : seed159=block158.getLastD seed158 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed158_valid checked158_ordinary
theorem checked159_ordinary : PrefixTicket.check seed159 block159=true := PrefixTicket.fastVectorCheck_implies checked159
theorem block159_valid : ∀ r∈block159,r.valid := PrefixTicket.checked_valid seed159_valid checked159_ordinary

theorem seed160_valid : seed160.valid := by
  have h : seed160=block159.getLastD seed159 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed159_valid checked159_ordinary
theorem checked160_ordinary : PrefixTicket.check seed160 block160=true := PrefixTicket.fastVectorCheck_implies checked160
theorem block160_valid : ∀ r∈block160,r.valid := PrefixTicket.checked_valid seed160_valid checked160_ordinary

theorem seed161_valid : seed161.valid := by
  have h : seed161=block160.getLastD seed160 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed160_valid checked160_ordinary
theorem checked161_ordinary : PrefixTicket.check seed161 block161=true := PrefixTicket.fastVectorCheck_implies checked161
theorem block161_valid : ∀ r∈block161,r.valid := PrefixTicket.checked_valid seed161_valid checked161_ordinary

theorem seed162_valid : seed162.valid := by
  have h : seed162=block161.getLastD seed161 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed161_valid checked161_ordinary
theorem checked162_ordinary : PrefixTicket.check seed162 block162=true := PrefixTicket.fastVectorCheck_implies checked162
theorem block162_valid : ∀ r∈block162,r.valid := PrefixTicket.checked_valid seed162_valid checked162_ordinary

theorem seed163_valid : seed163.valid := by
  have h : seed163=block162.getLastD seed162 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed162_valid checked162_ordinary
theorem checked163_ordinary : PrefixTicket.check seed163 block163=true := PrefixTicket.fastVectorCheck_implies checked163
theorem block163_valid : ∀ r∈block163,r.valid := PrefixTicket.checked_valid seed163_valid checked163_ordinary

theorem seed164_valid : seed164.valid := by
  have h : seed164=block163.getLastD seed163 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed163_valid checked163_ordinary
theorem checked164_ordinary : PrefixTicket.check seed164 block164=true := PrefixTicket.fastVectorCheck_implies checked164
theorem block164_valid : ∀ r∈block164,r.valid := PrefixTicket.checked_valid seed164_valid checked164_ordinary

theorem seed165_valid : seed165.valid := by
  have h : seed165=block164.getLastD seed164 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed164_valid checked164_ordinary
theorem checked165_ordinary : PrefixTicket.check seed165 block165=true := PrefixTicket.fastVectorCheck_implies checked165
theorem block165_valid : ∀ r∈block165,r.valid := PrefixTicket.checked_valid seed165_valid checked165_ordinary

theorem seed166_valid : seed166.valid := by
  have h : seed166=block165.getLastD seed165 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed165_valid checked165_ordinary
theorem checked166_ordinary : PrefixTicket.check seed166 block166=true := PrefixTicket.fastVectorCheck_implies checked166
theorem block166_valid : ∀ r∈block166,r.valid := PrefixTicket.checked_valid seed166_valid checked166_ordinary

theorem seed167_valid : seed167.valid := by
  have h : seed167=block166.getLastD seed166 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed166_valid checked166_ordinary
theorem checked167_ordinary : PrefixTicket.check seed167 block167=true := PrefixTicket.fastVectorCheck_implies checked167
theorem block167_valid : ∀ r∈block167,r.valid := PrefixTicket.checked_valid seed167_valid checked167_ordinary

def group06 : List PrefixTicket := (block144 ++ (block145 ++ (block146 ++ (block147 ++ (block148 ++ (block149 ++ (block150 ++ (block151 ++ (block152 ++ (block153 ++ (block154 ++ (block155 ++ (block156 ++ (block157 ++ (block158 ++ (block159 ++ (block160 ++ (block161 ++ (block162 ++ (block163 ++ (block164 ++ (block165 ++ (block166 ++ block167)))))))))))))))))))))))
theorem group06_valid : ∀ r∈group06,r.valid := appendValid block144_valid (appendValid block145_valid (appendValid block146_valid (appendValid block147_valid (appendValid block148_valid (appendValid block149_valid (appendValid block150_valid (appendValid block151_valid (appendValid block152_valid (appendValid block153_valid (appendValid block154_valid (appendValid block155_valid (appendValid block156_valid (appendValid block157_valid (appendValid block158_valid (appendValid block159_valid (appendValid block160_valid (appendValid block161_valid (appendValid block162_valid (appendValid block163_valid (appendValid block164_valid (appendValid block165_valid (appendValid block166_valid (block167_valid)))))))))))))))))))))))



theorem seed168_valid : seed168.valid := by
  have h : seed168=block167.getLastD seed167 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed167_valid checked167_ordinary
theorem checked168_ordinary : PrefixTicket.check seed168 block168=true := PrefixTicket.fastVectorCheck_implies checked168
theorem block168_valid : ∀ r∈block168,r.valid := PrefixTicket.checked_valid seed168_valid checked168_ordinary

theorem seed169_valid : seed169.valid := by
  have h : seed169=block168.getLastD seed168 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed168_valid checked168_ordinary
theorem checked169_ordinary : PrefixTicket.check seed169 block169=true := PrefixTicket.fastVectorCheck_implies checked169
theorem block169_valid : ∀ r∈block169,r.valid := PrefixTicket.checked_valid seed169_valid checked169_ordinary

theorem seed170_valid : seed170.valid := by
  have h : seed170=block169.getLastD seed169 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed169_valid checked169_ordinary
theorem checked170_ordinary : PrefixTicket.check seed170 block170=true := PrefixTicket.fastVectorCheck_implies checked170
theorem block170_valid : ∀ r∈block170,r.valid := PrefixTicket.checked_valid seed170_valid checked170_ordinary

theorem seed171_valid : seed171.valid := by
  have h : seed171=block170.getLastD seed170 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed170_valid checked170_ordinary
theorem checked171_ordinary : PrefixTicket.check seed171 block171=true := PrefixTicket.fastVectorCheck_implies checked171
theorem block171_valid : ∀ r∈block171,r.valid := PrefixTicket.checked_valid seed171_valid checked171_ordinary

theorem seed172_valid : seed172.valid := by
  have h : seed172=block171.getLastD seed171 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed171_valid checked171_ordinary
theorem checked172_ordinary : PrefixTicket.check seed172 block172=true := PrefixTicket.fastVectorCheck_implies checked172
theorem block172_valid : ∀ r∈block172,r.valid := PrefixTicket.checked_valid seed172_valid checked172_ordinary

theorem seed173_valid : seed173.valid := by
  have h : seed173=block172.getLastD seed172 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed172_valid checked172_ordinary
theorem checked173_ordinary : PrefixTicket.check seed173 block173=true := PrefixTicket.fastVectorCheck_implies checked173
theorem block173_valid : ∀ r∈block173,r.valid := PrefixTicket.checked_valid seed173_valid checked173_ordinary

theorem seed174_valid : seed174.valid := by
  have h : seed174=block173.getLastD seed173 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed173_valid checked173_ordinary
theorem checked174_ordinary : PrefixTicket.check seed174 block174=true := PrefixTicket.fastVectorCheck_implies checked174
theorem block174_valid : ∀ r∈block174,r.valid := PrefixTicket.checked_valid seed174_valid checked174_ordinary

theorem seed175_valid : seed175.valid := by
  have h : seed175=block174.getLastD seed174 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed174_valid checked174_ordinary
theorem checked175_ordinary : PrefixTicket.check seed175 block175=true := PrefixTicket.fastVectorCheck_implies checked175
theorem block175_valid : ∀ r∈block175,r.valid := PrefixTicket.checked_valid seed175_valid checked175_ordinary

theorem seed176_valid : seed176.valid := by
  have h : seed176=block175.getLastD seed175 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed175_valid checked175_ordinary
theorem checked176_ordinary : PrefixTicket.check seed176 block176=true := PrefixTicket.fastVectorCheck_implies checked176
theorem block176_valid : ∀ r∈block176,r.valid := PrefixTicket.checked_valid seed176_valid checked176_ordinary

theorem seed177_valid : seed177.valid := by
  have h : seed177=block176.getLastD seed176 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed176_valid checked176_ordinary
theorem checked177_ordinary : PrefixTicket.check seed177 block177=true := PrefixTicket.fastVectorCheck_implies checked177
theorem block177_valid : ∀ r∈block177,r.valid := PrefixTicket.checked_valid seed177_valid checked177_ordinary

theorem seed178_valid : seed178.valid := by
  have h : seed178=block177.getLastD seed177 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed177_valid checked177_ordinary
theorem checked178_ordinary : PrefixTicket.check seed178 block178=true := PrefixTicket.fastVectorCheck_implies checked178
theorem block178_valid : ∀ r∈block178,r.valid := PrefixTicket.checked_valid seed178_valid checked178_ordinary

theorem seed179_valid : seed179.valid := by
  have h : seed179=block178.getLastD seed178 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed178_valid checked178_ordinary
theorem checked179_ordinary : PrefixTicket.check seed179 block179=true := PrefixTicket.fastVectorCheck_implies checked179
theorem block179_valid : ∀ r∈block179,r.valid := PrefixTicket.checked_valid seed179_valid checked179_ordinary

theorem seed180_valid : seed180.valid := by
  have h : seed180=block179.getLastD seed179 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed179_valid checked179_ordinary
theorem checked180_ordinary : PrefixTicket.check seed180 block180=true := PrefixTicket.fastVectorCheck_implies checked180
theorem block180_valid : ∀ r∈block180,r.valid := PrefixTicket.checked_valid seed180_valid checked180_ordinary

theorem seed181_valid : seed181.valid := by
  have h : seed181=block180.getLastD seed180 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed180_valid checked180_ordinary
theorem checked181_ordinary : PrefixTicket.check seed181 block181=true := PrefixTicket.fastVectorCheck_implies checked181
theorem block181_valid : ∀ r∈block181,r.valid := PrefixTicket.checked_valid seed181_valid checked181_ordinary

theorem seed182_valid : seed182.valid := by
  have h : seed182=block181.getLastD seed181 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed181_valid checked181_ordinary
theorem checked182_ordinary : PrefixTicket.check seed182 block182=true := PrefixTicket.fastVectorCheck_implies checked182
theorem block182_valid : ∀ r∈block182,r.valid := PrefixTicket.checked_valid seed182_valid checked182_ordinary

theorem seed183_valid : seed183.valid := by
  have h : seed183=block182.getLastD seed182 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed182_valid checked182_ordinary
theorem checked183_ordinary : PrefixTicket.check seed183 block183=true := PrefixTicket.fastVectorCheck_implies checked183
theorem block183_valid : ∀ r∈block183,r.valid := PrefixTicket.checked_valid seed183_valid checked183_ordinary

theorem seed184_valid : seed184.valid := by
  have h : seed184=block183.getLastD seed183 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed183_valid checked183_ordinary
theorem checked184_ordinary : PrefixTicket.check seed184 block184=true := PrefixTicket.fastVectorCheck_implies checked184
theorem block184_valid : ∀ r∈block184,r.valid := PrefixTicket.checked_valid seed184_valid checked184_ordinary

theorem seed185_valid : seed185.valid := by
  have h : seed185=block184.getLastD seed184 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed184_valid checked184_ordinary
theorem checked185_ordinary : PrefixTicket.check seed185 block185=true := PrefixTicket.fastVectorCheck_implies checked185
theorem block185_valid : ∀ r∈block185,r.valid := PrefixTicket.checked_valid seed185_valid checked185_ordinary

theorem seed186_valid : seed186.valid := by
  have h : seed186=block185.getLastD seed185 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed185_valid checked185_ordinary
theorem checked186_ordinary : PrefixTicket.check seed186 block186=true := PrefixTicket.fastVectorCheck_implies checked186
theorem block186_valid : ∀ r∈block186,r.valid := PrefixTicket.checked_valid seed186_valid checked186_ordinary

theorem seed187_valid : seed187.valid := by
  have h : seed187=block186.getLastD seed186 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed186_valid checked186_ordinary
theorem checked187_ordinary : PrefixTicket.check seed187 block187=true := PrefixTicket.fastVectorCheck_implies checked187
theorem block187_valid : ∀ r∈block187,r.valid := PrefixTicket.checked_valid seed187_valid checked187_ordinary

theorem seed188_valid : seed188.valid := by
  have h : seed188=block187.getLastD seed187 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed187_valid checked187_ordinary
theorem checked188_ordinary : PrefixTicket.check seed188 block188=true := PrefixTicket.fastVectorCheck_implies checked188
theorem block188_valid : ∀ r∈block188,r.valid := PrefixTicket.checked_valid seed188_valid checked188_ordinary

theorem seed189_valid : seed189.valid := by
  have h : seed189=block188.getLastD seed188 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed188_valid checked188_ordinary
theorem checked189_ordinary : PrefixTicket.check seed189 block189=true := PrefixTicket.fastVectorCheck_implies checked189
theorem block189_valid : ∀ r∈block189,r.valid := PrefixTicket.checked_valid seed189_valid checked189_ordinary

theorem seed190_valid : seed190.valid := by
  have h : seed190=block189.getLastD seed189 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed189_valid checked189_ordinary
theorem checked190_ordinary : PrefixTicket.check seed190 block190=true := PrefixTicket.fastVectorCheck_implies checked190
theorem block190_valid : ∀ r∈block190,r.valid := PrefixTicket.checked_valid seed190_valid checked190_ordinary

theorem seed191_valid : seed191.valid := by
  have h : seed191=block190.getLastD seed190 := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed190_valid checked190_ordinary
theorem checked191_ordinary : PrefixTicket.check seed191 block191=true := PrefixTicket.fastVectorCheck_implies checked191
theorem block191_valid : ∀ r∈block191,r.valid := PrefixTicket.checked_valid seed191_valid checked191_ordinary

def group07 : List PrefixTicket := (block168 ++ (block169 ++ (block170 ++ (block171 ++ (block172 ++ (block173 ++ (block174 ++ (block175 ++ (block176 ++ (block177 ++ (block178 ++ (block179 ++ (block180 ++ (block181 ++ (block182 ++ (block183 ++ (block184 ++ (block185 ++ (block186 ++ (block187 ++ (block188 ++ (block189 ++ (block190 ++ block191)))))))))))))))))))))))
theorem group07_valid : ∀ r∈group07,r.valid := appendValid block168_valid (appendValid block169_valid (appendValid block170_valid (appendValid block171_valid (appendValid block172_valid (appendValid block173_valid (appendValid block174_valid (appendValid block175_valid (appendValid block176_valid (appendValid block177_valid (appendValid block178_valid (appendValid block179_valid (appendValid block180_valid (appendValid block181_valid (appendValid block182_valid (appendValid block183_valid (appendValid block184_valid (appendValid block185_valid (appendValid block186_valid (appendValid block187_valid (appendValid block188_valid (appendValid block189_valid (appendValid block190_valid (block191_valid)))))))))))))))))))))))

end Second.Frames.MiddlePrefixHigh
