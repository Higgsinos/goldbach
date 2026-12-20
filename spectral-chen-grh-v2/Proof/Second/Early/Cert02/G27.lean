import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G27
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row108 : Row02 := ⟨332,32048,33065,1096,31804,1534508403⟩
theorem checked108 : checkListRow02 row108=true := by decide +kernel
def row109 : Row02 := ⟨333,33065,34115,1096,32854,1575228195⟩
theorem checked109 : checkListRow02 row109=true := by decide +kernel
def row110 : Row02 := ⟨334,34115,35198,1096,33937,1616287833⟩
theorem checked110 : checkListRow02 row110=true := by decide +kernel
def row111 : Row02 := ⟨335,35198,36315,1167,35054,1572678947⟩
theorem checked111 : checkListRow02 row111=true := by decide +kernel
def subset : List Row02 := [row108,row109,row110,row111]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked108,checked109,checked110,checked111,Bool.true_and]
end Second.Early.Cert02.G27
