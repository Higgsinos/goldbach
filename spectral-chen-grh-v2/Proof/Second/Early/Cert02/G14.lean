import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G14
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row56 : Row02 := ⟨280,6310,6511,356,5250,1176799371⟩
theorem checked56 : checkListRow02 row56=true := by decide +kernel
def row57 : Row02 := ⟨281,6511,6717,378,5456,1104086655⟩
theorem checked57 : checkListRow02 row57=true := by decide +kernel
def row58 : Row02 := ⟨282,6717,6930,378,5669,1144685193⟩
theorem checked58 : checkListRow02 row58=true := by decide +kernel
def row59 : Row02 := ⟨283,6930,7150,378,5889,1185816906⟩
theorem checked59 : checkListRow02 row59=true := by decide +kernel
def subset : List Row02 := [row56,row57,row58,row59]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked56,checked57,checked58,checked59,Bool.true_and]
end Second.Early.Cert02.G14
