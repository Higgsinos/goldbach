import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G24
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row96 : Row02 := ⟨320,22026,22725,854,21464,1433842227⟩
theorem checked96 : checkListRow02 row96=true := by decide +kernel
def row97 : Row02 := ⟨321,22725,23447,854,22186,1474625669⟩
theorem checked97 : checkListRow02 row97=true := by decide +kernel
def row98 : Row02 := ⟨322,23447,24191,854,22930,1515819197⟩
theorem checked98 : checkListRow02 row98=true := by decide +kernel
def row99 : Row02 := ⟨323,24191,24959,909,23698,1451263078⟩
theorem checked99 : checkListRow02 row99=true := by decide +kernel
def subset : List Row02 := [row96,row97,row98,row99]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked96,checked97,checked98,checked99,Bool.true_and]
end Second.Early.Cert02.G24
