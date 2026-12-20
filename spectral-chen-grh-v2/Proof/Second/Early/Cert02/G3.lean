import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G3
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row12 : Row02 := ⟨236,1595,1646,148,385,724453547⟩
theorem checked12 : checkListRow02 row12=true := by decide +kernel
def row13 : Row02 := ⟨237,1646,1698,148,437,762367386⟩
theorem checked13 : checkListRow02 row13=true := by decide +kernel
def row14 : Row02 := ⟨238,1698,1752,148,491,801360165⟩
theorem checked14 : checkListRow02 row14=true := by decide +kernel
def row15 : Row02 := ⟨239,1752,1808,157,547,728539298⟩
theorem checked15 : checkListRow02 row15=true := by decide +kernel
def subset : List Row02 := [row12,row13,row14,row15]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked12,checked13,checked14,checked15,Bool.true_and]
end Second.Early.Cert02.G3
