import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G4
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row16 : Row02 := ⟨240,1808,1865,157,604,766514558⟩
theorem checked16 : checkListRow02 row16=true := by decide +kernel
def row17 : Row02 := ⟨241,1865,1924,157,663,805189684⟩
theorem checked17 : checkListRow02 row17=true := by decide +kernel
def row18 : Row02 := ⟨242,1924,1985,168,724,779860123⟩
theorem checked18 : checkListRow02 row18=true := by decide +kernel
def row19 : Row02 := ⟨243,1985,2048,168,787,818618213⟩
theorem checked19 : checkListRow02 row19=true := by decide +kernel
def subset : List Row02 := [row16,row17,row18,row19]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked16,checked17,checked18,checked19,Bool.true_and]
end Second.Early.Cert02.G4
