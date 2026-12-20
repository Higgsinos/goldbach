import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G26
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row104 : Row02 := ⟨328,28282,29180,967,27919,1571298058⟩
theorem checked104 : checkListRow02 row104=true := by decide +kernel
def row105 : Row02 := ⟨329,29180,30106,1030,28845,1518795540⟩
theorem checked105 : checkListRow02 row105=true := by decide +kernel
def row106 : Row02 := ⟨330,30106,31062,1030,29801,1559622583⟩
theorem checked106 : checkListRow02 row106=true := by decide +kernel
def row107 : Row02 := ⟨331,31062,32048,1030,30787,1600805009⟩
theorem checked107 : checkListRow02 row107=true := by decide +kernel
def subset : List Row02 := [row104,row105,row106,row107]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked104,checked105,checked106,checked107,Bool.true_and]
end Second.Early.Cert02.G26
