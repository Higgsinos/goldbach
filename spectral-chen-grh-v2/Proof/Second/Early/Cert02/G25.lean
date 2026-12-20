import Second.Early.VeryShortCheck
namespace Second.Early.Cert02.G25
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def row100 : Row02 := ⟨324,24959,25751,909,24490,1491970833⟩
theorem checked100 : checkListRow02 row100=true := by decide +kernel
def row101 : Row02 := ⟨325,25751,26568,909,25307,1533029120⟩
theorem checked101 : checkListRow02 row101=true := by decide +kernel
def row102 : Row02 := ⟨326,26568,27412,967,26151,1489299999⟩
theorem checked102 : checkListRow02 row102=true := by decide +kernel
def row103 : Row02 := ⟨327,27412,28282,967,27021,1530127157⟩
theorem checked103 : checkListRow02 row103=true := by decide +kernel
def subset : List Row02 := [row100,row101,row102,row103]
theorem checked : subset.all checkListRow02=true := by simp only [subset,List.all_cons,List.all_nil,checked100,checked101,checked102,checked103,Bool.true_and]
end Second.Early.Cert02.G25
