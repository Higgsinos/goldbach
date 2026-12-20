import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G19
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row76 : Row02 := ⟨300,11789,12164,551,10903,1309519461⟩
theorem checked76 : checkListRow02 row76=true := by decide +kernel
def row77 : Row02 := ⟨301,12164,12550,551,11289,1350931141⟩
theorem checked77 : checkListRow02 row77=true := by decide +kernel
def row78 : Row02 := ⟨302,12550,12948,586,11687,1277090347⟩
theorem checked78 : checkListRow02 row78=true := by decide +kernel
def row79 : Row02 := ⟨303,12948,13359,586,12098,1317918962⟩
theorem checked79 : checkListRow02 row79=true := by decide +kernel
def subset : List Row02 := [row76,row77,row78,row79]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked76,checked77,checked78,checked79,Bool.true_and]
end Second.Early.Cert02.G19
