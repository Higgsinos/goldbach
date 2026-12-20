import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G10
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row40 : Row02 := ⟨264,3827,3949,260,2688,991793812⟩
theorem checked40 : checkListRow02 row40=true := by decide +kernel
def row41 : Row02 := ⟨265,3949,4074,260,2813,1032488791⟩
theorem checked41 : checkListRow02 row41=true := by decide +kernel
def row42 : Row02 := ⟨266,4074,4203,277,2942,946509917⟩
theorem checked42 : checkListRow02 row42=true := by decide +kernel
def row43 : Row02 := ⟨267,4203,4337,277,3076,986013109⟩
theorem checked43 : checkListRow02 row43=true := by decide +kernel
def subset : List Row02 := [row40,row41,row42,row43]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked40,checked41,checked42,checked43,Bool.true_and]
end Second.Early.Cert02.G10
