import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G8
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row32 : Row02 := ⟨256,2980,3075,215,1814,937194172⟩
theorem checked32 : checkListRow02 row32=true := by decide +kernel
def row33 : Row02 := ⟨257,3075,3173,229,1912,958773169⟩
theorem checked33 : checkListRow02 row33=true := by decide +kernel
def row34 : Row02 := ⟨258,3173,3273,229,2012,999743928⟩
theorem checked34 : checkListRow02 row34=true := by decide +kernel
def row35 : Row02 := ⟨259,3273,3377,229,2116,1041508433⟩
theorem checked35 : checkListRow02 row35=true := by decide +kernel
def subset : List Row02 := [row32,row33,row34,row35]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked32,checked33,checked34,checked35,Bool.true_and]
end Second.Early.Cert02.G8
