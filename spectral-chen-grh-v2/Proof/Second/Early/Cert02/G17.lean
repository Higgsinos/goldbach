import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G17
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row68 : Row02 := ⟨292,9181,9473,457,8212,1245572226⟩
theorem checked68 : checkListRow02 row68=true := by decide +kernel
def row69 : Row02 := ⟨293,9473,9774,486,8513,1167397267⟩
theorem checked69 : checkListRow02 row69=true := by decide +kernel
def row70 : Row02 := ⟨294,9774,10084,486,8823,1207593008⟩
theorem checked70 : checkListRow02 row70=true := by decide +kernel
def row71 : Row02 := ⟨295,10084,10404,486,9143,1248272971⟩
theorem checked71 : checkListRow02 row71=true := by decide +kernel
def subset : List Row02 := [row68,row69,row70,row71]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked68,checked69,checked70,checked71,Bool.true_and]
end Second.Early.Cert02.G17
