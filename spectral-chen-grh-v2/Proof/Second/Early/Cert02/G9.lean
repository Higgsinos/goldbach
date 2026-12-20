import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G9
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row36 : Row02 := ⟨260,3377,3485,244,2224,905537145⟩
theorem checked36 : checkListRow02 row36=true := by decide +kernel
def row37 : Row02 := ⟨261,3485,3595,244,2334,945193849⟩
theorem checked37 : checkListRow02 row37=true := by decide +kernel
def row38 : Row02 := ⟨262,3595,3709,244,2448,985462289⟩
theorem checked38 : checkListRow02 row38=true := by decide +kernel
def row39 : Row02 := ⟨263,3709,3827,260,2566,951867259⟩
theorem checked39 : checkListRow02 row39=true := by decide +kernel
def subset : List Row02 := [row36,row37,row38,row39]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked36,checked37,checked38,checked39,Bool.true_and]
end Second.Early.Cert02.G9
