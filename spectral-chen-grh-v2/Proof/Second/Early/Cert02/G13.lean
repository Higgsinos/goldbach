import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G13
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row52 : Row02 := ⟨276,5569,5745,334,4484,1099454233⟩
theorem checked52 : checkListRow02 row52=true := by decide +kernel
def row53 : Row02 := ⟨277,5745,5928,334,4667,1140490359⟩
theorem checked53 : checkListRow02 row53=true := by decide +kernel
def row54 : Row02 := ⟨278,5928,6116,356,4855,1094747519⟩
theorem checked54 : checkListRow02 row54=true := by decide +kernel
def row55 : Row02 := ⟨279,6116,6310,356,5049,1135535956⟩
theorem checked55 : checkListRow02 row55=true := by decide +kernel
def subset : List Row02 := [row52,row53,row54,row55]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked52,checked53,checked54,checked55,Bool.true_and]
end Second.Early.Cert02.G13
