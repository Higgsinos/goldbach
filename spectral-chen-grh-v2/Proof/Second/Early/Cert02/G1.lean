import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G1
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row4 : Row02 := ⟨228,1242,1282,123,207,626157281⟩
theorem checked4 : checkListRow02 row4=true := by decide +kernel
def row5 : Row02 := ⟨229,1282,1322,123,216,662153152⟩
theorem checked5 : checkListRow02 row5=true := by decide +kernel
def row6 : Row02 := ⟨230,1322,1364,130,218,667136116⟩
theorem checked6 : checkListRow02 row6=true := by decide +kernel
def row7 : Row02 := ⟨231,1364,1408,130,222,704253230⟩
theorem checked7 : checkListRow02 row7=true := by decide +kernel
def subset : List Row02 := [row4,row5,row6,row7]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked4,checked5,checked6,checked7,Bool.true_and]
end Second.Early.Cert02.G1
