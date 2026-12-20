import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G20
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row80 : Row02 := ⟨304,13359,13783,586,12522,1359170001⟩
theorem checked80 : checkListRow02 row80=true := by decide +kernel
def row81 : Row02 := ⟨305,13783,14221,624,12960,1309348299⟩
theorem checked81 : checkListRow02 row81=true := by decide +kernel
def row82 : Row02 := ⟨306,14221,14672,624,13411,1350215410⟩
theorem checked82 : checkListRow02 row82=true := by decide +kernel
def row83 : Row02 := ⟨307,14672,15138,624,13877,1391435550⟩
theorem checked83 : checkListRow02 row83=true := by decide +kernel
def subset : List Row02 := [row80,row81,row82,row83]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked80,checked81,checked82,checked83,Bool.true_and]
end Second.Early.Cert02.G20
