import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row0 : Row02 := ⟨224,1096,1131,108,189,705401858⟩
theorem checked0 : checkListRow02 row0=true := by decide +kernel
def row1 : Row02 := ⟨225,1131,1167,115,192,524473779⟩
theorem checked1 : checkListRow02 row1=true := by decide +kernel
def row2 : Row02 := ⟨226,1167,1204,115,197,557376158⟩
theorem checked2 : checkListRow02 row2=true := by decide +kernel
def row3 : Row02 := ⟨227,1204,1242,123,203,591335751⟩
theorem checked3 : checkListRow02 row3=true := by decide +kernel
def subset : List Row02 := [row0,row1,row2,row3]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,Bool.true_and]
end Second.Early.Cert02.G0
