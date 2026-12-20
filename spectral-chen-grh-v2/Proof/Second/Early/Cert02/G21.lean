import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G21
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row84 : Row02 := ⟨308,15138,15619,665,14358,1297722023⟩
theorem checked84 : checkListRow02 row84=true := by decide +kernel
def row85 : Row02 := ⟨309,15619,16114,665,14853,1338088943⟩
theorem checked85 : checkListRow02 row85=true := by decide +kernel
def row86 : Row02 := ⟨310,16114,16626,665,15365,1378901222⟩
theorem checked86 : checkListRow02 row86=true := by decide +kernel
def row87 : Row02 := ⟨311,16626,17154,708,15893,1344787456⟩
theorem checked87 : checkListRow02 row87=true := by decide +kernel
def subset : List Row02 := [row84,row85,row86,row87]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked84,checked85,checked86,checked87,Bool.true_and]
end Second.Early.Cert02.G21
