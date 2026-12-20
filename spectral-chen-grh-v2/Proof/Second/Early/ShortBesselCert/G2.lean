import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G2
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked16 : r16.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked17 : r17.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked18 : r18.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked19 : r19.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked20 : r20.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked21 : r21.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked22 : r22.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked23 : r23.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def rows : List ShortBesselRow := [r16,r17,r18,r19,r20,r21,r22,r23]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,decide_true,Bool.true_and]
end G2
end Second.Early.ShortBesselRows
