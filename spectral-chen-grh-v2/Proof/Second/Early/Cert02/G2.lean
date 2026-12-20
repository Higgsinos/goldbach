import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G2
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row8 : Row02 := ⟨232,1408,1452,130,230,742200810⟩
theorem checked8 : checkListRow02 row8=true := by decide +kernel
def row9 : Row02 := ⟨233,1452,1498,139,238,677135652⟩
theorem checked9 : checkListRow02 row9=true := by decide +kernel
def row10 : Row02 := ⟨234,1498,1546,139,285,714003574⟩
theorem checked10 : checkListRow02 row10=true := by decide +kernel
def row11 : Row02 := ⟨235,1546,1595,139,334,751810995⟩
theorem checked11 : checkListRow02 row11=true := by decide +kernel
def subset : List Row02 := [row8,row9,row10,row11]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked8,checked9,checked10,checked11,Bool.true_and]
end Second.Early.Cert02.G2
