import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G16
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row64 : Row02 := ⟨288,8103,8360,429,7099,1200417738⟩
theorem checked64 : checkListRow02 row64=true := by decide +kernel
def row65 : Row02 := ⟨289,8360,8625,429,7364,1241676409⟩
theorem checked65 : checkListRow02 row65=true := by decide +kernel
def row66 : Row02 := ⟨290,8625,8899,457,7638,1164113920⟩
theorem checked66 : checkListRow02 row66=true := by decide +kernel
def row67 : Row02 := ⟨291,8899,9181,457,7920,1204610182⟩
theorem checked67 : checkListRow02 row67=true := by decide +kernel
def subset : List Row02 := [row64,row65,row66,row67]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked64,checked65,checked66,checked67,Bool.true_and]
end Second.Early.Cert02.G16
