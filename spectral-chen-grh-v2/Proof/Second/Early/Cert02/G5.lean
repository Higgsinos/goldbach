import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G5
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row20 : Row02 := ⟨244,2048,2113,168,852,858300615⟩
theorem checked20 : checkListRow02 row20=true := by decide +kernel
def row21 : Row02 := ⟨245,2113,2180,179,919,804317595⟩
theorem checked21 : checkListRow02 row21=true := by decide +kernel
def row22 : Row02 := ⟨246,2180,2250,179,989,843574965⟩
theorem checked22 : checkListRow02 row22=true := by decide +kernel
def row23 : Row02 := ⟨247,2250,2321,179,1060,883439524⟩
theorem checked23 : checkListRow02 row23=true := by decide +kernel
def subset : List Row02 := [row20,row21,row22,row23]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked20,checked21,checked22,checked23,Bool.true_and]
end Second.Early.Cert02.G5
