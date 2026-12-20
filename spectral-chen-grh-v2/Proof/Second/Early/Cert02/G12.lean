import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G12
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row48 : Row02 := ⟨272,4914,5070,314,3809,1018064940⟩
theorem checked48 : checkListRow02 row48=true := by decide +kernel
def row49 : Row02 := ⟨273,5070,5231,314,3970,1058288915⟩
theorem checked49 : checkListRow02 row49=true := by decide +kernel
def row50 : Row02 := ⟨274,5231,5397,314,4136,1099113452⟩
theorem checked50 : checkListRow02 row50=true := by decide +kernel
def row51 : Row02 := ⟨275,5397,5569,334,4308,1059021243⟩
theorem checked51 : checkListRow02 row51=true := by decide +kernel
def subset : List Row02 := [row48,row49,row50,row51]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked48,checked49,checked50,checked51,Bool.true_and]
end Second.Early.Cert02.G12
