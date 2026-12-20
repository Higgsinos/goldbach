import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G15
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row60 : Row02 := ⟨284,7150,7377,403,6116,1131140069⟩
theorem checked60 : checkListRow02 row60=true := by decide +kernel
def row61 : Row02 := ⟨285,7377,7612,403,6351,1171815008⟩
theorem checked61 : checkListRow02 row61=true := by decide +kernel
def row62 : Row02 := ⟨286,7612,7853,403,6592,1212977919⟩
theorem checked62 : checkListRow02 row62=true := by decide +kernel
def row63 : Row02 := ⟨287,7853,8103,429,6842,1159737162⟩
theorem checked63 : checkListRow02 row63=true := by decide +kernel
def subset : List Row02 := [row60,row61,row62,row63]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked60,checked61,checked62,checked63,Bool.true_and]
end Second.Early.Cert02.G15
