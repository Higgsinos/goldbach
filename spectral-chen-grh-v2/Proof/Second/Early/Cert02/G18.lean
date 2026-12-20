import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G18
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row72 : Row02 := ⟨296,10404,10734,518,9473,1202656011⟩
theorem checked72 : checkListRow02 row72=true := by decide +kernel
def row73 : Row02 := ⟨297,10734,11075,518,9814,1243036701⟩
theorem checked73 : checkListRow02 row73=true := by decide +kernel
def row74 : Row02 := ⟨298,11075,11427,518,10166,1283860860⟩
theorem checked74 : checkListRow02 row74=true := by decide +kernel
def row75 : Row02 := ⟨299,11427,11789,551,10528,1268542284⟩
theorem checked75 : checkListRow02 row75=true := by decide +kernel
def subset : List Row02 := [row72,row73,row74,row75]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked72,checked73,checked74,checked75,Bool.true_and]
end Second.Early.Cert02.G18
