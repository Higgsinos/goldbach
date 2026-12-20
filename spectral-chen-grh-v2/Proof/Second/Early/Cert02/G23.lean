import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G23
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row92 : Row02 := ⟨316,19438,20055,753,18794,1476619576⟩
theorem checked92 : checkListRow02 row92=true := by decide +kernel
def row93 : Row02 := ⟨317,20055,20691,802,19430,1427673459⟩
theorem checked93 : checkListRow02 row93=true := by decide +kernel
def row94 : Row02 := ⟨318,20691,21348,802,20087,1468756488⟩
theorem checked94 : checkListRow02 row94=true := by decide +kernel
def row95 : Row02 := ⟨319,21348,22026,802,20765,1510217762⟩
theorem checked95 : checkListRow02 row95=true := by decide +kernel
def subset : List Row02 := [row92,row93,row94,row95]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked92,checked93,checked94,checked95,Bool.true_and]
end Second.Early.Cert02.G23
