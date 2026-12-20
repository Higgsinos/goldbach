import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G3
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked24 : r24.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked25 : r25.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked26 : r26.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked27 : r27.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked28 : r28.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked29 : r29.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked30 : r30.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked31 : r31.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def rows : List ShortBesselRow := [r24,r25,r26,r27,r28,r29,r30,r31]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,decide_true,Bool.true_and]
end G3
end Second.Early.ShortBesselRows
