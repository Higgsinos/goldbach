import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G11
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row44 : Row02 := ⟨268,4337,4474,277,3213,1026134506⟩
theorem checked44 : checkListRow02 row44=true := by decide +kernel
def row45 : Row02 := ⟨269,4474,4616,295,3355,967544590⟩
theorem checked45 : checkListRow02 row45=true := by decide +kernel
def row46 : Row02 := ⟨270,4616,4763,295,3502,1007149452⟩
theorem checked46 : checkListRow02 row46=true := by decide +kernel
def row47 : Row02 := ⟨271,4763,4914,295,3653,1047353728⟩
theorem checked47 : checkListRow02 row47=true := by decide +kernel
def subset : List Row02 := [row44,row45,row46,row47]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked44,checked45,checked46,checked47,Bool.true_and]
end Second.Early.Cert02.G11
