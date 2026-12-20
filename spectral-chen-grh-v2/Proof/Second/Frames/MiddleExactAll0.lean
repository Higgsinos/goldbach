import Second.Frames.MiddleExactBundle000
import Second.Frames.MiddleExactBundle001
import Second.Frames.MiddleExactBundle002
import Second.Frames.MiddleExactBundle003
import Second.Frames.MiddleExactBundle004
namespace Second.Frames.ExactMiddleRow
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
def allLowRows : List ExactMiddleRow := (rows000 ++ (rows001 ++ (rows002 ++ (rows003 ++ (rows004 ++ (rows005 ++ (rows006 ++ (rows007 ++ (rows008 ++ (rows009 ++ (rows010 ++ (rows011 ++ (rows012 ++ (rows013 ++ (rows014 ++ (rows015 ++ (rows016 ++ (rows017 ++ rows018))))))))))))))))))
private theorem appendChecked {P : ExactMiddleRow→Prop} {xs ys : List ExactMiddleRow} (hx : ∀ r∈xs,P r) (hy : ∀ r∈ys,P r) : ∀ r∈xs++ys,P r := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem allLowRows_checked (r : ExactMiddleRow) (hr : r∈allLowRows) : r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := by
  have h0 : ∀ r∈rows000,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows000_good r hr),of_decide_eq_true (List.all_eq_true.mp rows000_source r hr)⟩
  have h1 : ∀ r∈rows001,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows001_good r hr),of_decide_eq_true (List.all_eq_true.mp rows001_source r hr)⟩
  have h2 : ∀ r∈rows002,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows002_good r hr),of_decide_eq_true (List.all_eq_true.mp rows002_source r hr)⟩
  have h3 : ∀ r∈rows003,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows003_good r hr),of_decide_eq_true (List.all_eq_true.mp rows003_source r hr)⟩
  have h4 : ∀ r∈rows004,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows004_good r hr),of_decide_eq_true (List.all_eq_true.mp rows004_source r hr)⟩
  have h5 : ∀ r∈rows005,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows005_good r hr),of_decide_eq_true (List.all_eq_true.mp rows005_source r hr)⟩
  have h6 : ∀ r∈rows006,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows006_good r hr),of_decide_eq_true (List.all_eq_true.mp rows006_source r hr)⟩
  have h7 : ∀ r∈rows007,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows007_good r hr),of_decide_eq_true (List.all_eq_true.mp rows007_source r hr)⟩
  have h8 : ∀ r∈rows008,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows008_good r hr),of_decide_eq_true (List.all_eq_true.mp rows008_source r hr)⟩
  have h9 : ∀ r∈rows009,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows009_good r hr),of_decide_eq_true (List.all_eq_true.mp rows009_source r hr)⟩
  have h10 : ∀ r∈rows010,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows010_good r hr),of_decide_eq_true (List.all_eq_true.mp rows010_source r hr)⟩
  have h11 : ∀ r∈rows011,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows011_good r hr),of_decide_eq_true (List.all_eq_true.mp rows011_source r hr)⟩
  have h12 : ∀ r∈rows012,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows012_good r hr),of_decide_eq_true (List.all_eq_true.mp rows012_source r hr)⟩
  have h13 : ∀ r∈rows013,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows013_good r hr),of_decide_eq_true (List.all_eq_true.mp rows013_source r hr)⟩
  have h14 : ∀ r∈rows014,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows014_good r hr),of_decide_eq_true (List.all_eq_true.mp rows014_source r hr)⟩
  have h15 : ∀ r∈rows015,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows015_good r hr),of_decide_eq_true (List.all_eq_true.mp rows015_source r hr)⟩
  have h16 : ∀ r∈rows016,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows016_good r hr),of_decide_eq_true (List.all_eq_true.mp rows016_source r hr)⟩
  have h17 : ∀ r∈rows017,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows017_good r hr),of_decide_eq_true (List.all_eq_true.mp rows017_source r hr)⟩
  have h18 : ∀ r∈rows018,r.good MiddlePrefix.allLow.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows018_good r hr),of_decide_eq_true (List.all_eq_true.mp rows018_source r hr)⟩
  exact (appendChecked h0 (appendChecked h1 (appendChecked h2 (appendChecked h3 (appendChecked h4 (appendChecked h5 (appendChecked h6 (appendChecked h7 (appendChecked h8 (appendChecked h9 (appendChecked h10 (appendChecked h11 (appendChecked h12 (appendChecked h13 (appendChecked h14 (appendChecked h15 (appendChecked h16 (appendChecked h17 (h18))))))))))))))))))) r hr
end Second.Frames.ExactMiddleRow
