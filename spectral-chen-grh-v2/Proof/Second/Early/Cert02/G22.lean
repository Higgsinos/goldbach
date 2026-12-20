import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G22
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row88 : Row02 := ⟨312,17154,17698,708,16437,1385465477⟩
theorem checked88 : checkListRow02 row88=true := by decide +kernel
def row89 : Row02 := ⟨313,17698,18260,708,16999,1426555835⟩
theorem checked89 : checkListRow02 row89=true := by decide +kernel
def row90 : Row02 := ⟨314,18260,18840,753,17579,1394267677⟩
theorem checked90 : checkListRow02 row90=true := by decide +kernel
def row91 : Row02 := ⟨315,18840,19438,753,18177,1435254795⟩
theorem checked91 : checkListRow02 row91=true := by decide +kernel
def subset : List Row02 := [row88,row89,row90,row91]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked88,checked89,checked90,checked91,Bool.true_and]
end Second.Early.Cert02.G22
