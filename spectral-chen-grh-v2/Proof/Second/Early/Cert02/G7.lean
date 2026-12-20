import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G7
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row28 : Row02 := ⟨252,2630,2714,202,1453,808954972⟩
theorem checked28 : checkListRow02 row28=true := by decide +kernel
def row29 : Row02 := ⟨253,2714,2800,202,1539,847312509⟩
theorem checked29 : checkListRow02 row29=true := by decide +kernel
def row30 : Row02 := ⟨254,2800,2889,215,1628,857899843⟩
theorem checked30 : checkListRow02 row30=true := by decide +kernel
def row31 : Row02 := ⟨255,2889,2980,215,1719,897240617⟩
theorem checked31 : checkListRow02 row31=true := by decide +kernel
def subset : List Row02 := [row28,row29,row30,row31]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked28,checked29,checked30,checked31,Bool.true_and]
end Second.Early.Cert02.G7
