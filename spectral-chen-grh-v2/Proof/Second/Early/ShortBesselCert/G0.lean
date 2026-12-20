import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G0
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked0 : r0.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked1 : r1.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked2 : r2.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked3 : r3.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked4 : r4.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked5 : r5.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked6 : r6.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked7 : r7.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def rows : List ShortBesselRow := [r0,r1,r2,r3,r4,r5,r6,r7]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,decide_true,Bool.true_and]
end G0
end Second.Early.ShortBesselRows
