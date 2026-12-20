import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G1
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked8 : r8.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked9 : r9.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked10 : r10.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked11 : r11.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked12 : r12.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked13 : r13.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked14 : r14.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked15 : r15.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def rows : List ShortBesselRow := [r8,r9,r10,r11,r12,r13,r14,r15]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,decide_true,Bool.true_and]
end G1
end Second.Early.ShortBesselRows
