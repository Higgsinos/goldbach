import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G6
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row24 : Row02 := ⟨248,2321,2395,190,1134,822768442⟩
theorem checked24 : checkListRow02 row24=true := by decide +kernel
def row25 : Row02 := ⟨249,2395,2471,190,1210,862069409⟩
theorem checked25 : checkListRow02 row25=true := by decide +kernel
def row26 : Row02 := ⟨250,2471,2549,190,1288,901884384⟩
theorem checked26 : checkListRow02 row26=true := by decide +kernel
def row27 : Row02 := ⟨251,2549,2630,202,1369,771254514⟩
theorem checked27 : checkListRow02 row27=true := by decide +kernel
def subset : List Row02 := [row24,row25,row26,row27]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked24,checked25,checked26,checked27,Bool.true_and]
end Second.Early.Cert02.G6
