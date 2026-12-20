import Second.Frames.MiddleExactBundle100
import Second.Frames.MiddleExactBundle101
import Second.Frames.MiddleExactBundle102
import Second.Frames.MiddleExactBundle103
import Second.Frames.MiddleExactBundle104
import Second.Frames.MiddleExactBundle105
import Second.Frames.MiddleExactBundle106
namespace Second.Frames.ExactMiddleRow
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
def allMidRows : List ExactMiddleRow := (rows100 ++ (rows101 ++ (rows102 ++ (rows103 ++ (rows104 ++ (rows105 ++ (rows106 ++ (rows107 ++ (rows108 ++ (rows109 ++ (rows110 ++ (rows111 ++ (rows112 ++ (rows113 ++ (rows114 ++ (rows115 ++ (rows116 ++ (rows117 ++ (rows118 ++ (rows119 ++ (rows120 ++ (rows121 ++ (rows122 ++ (rows123 ++ (rows124 ++ (rows125 ++ rows126))))))))))))))))))))))))))
private theorem appendChecked {P : ExactMiddleRow→Prop} {xs ys : List ExactMiddleRow} (hx : ∀ r∈xs,P r) (hy : ∀ r∈ys,P r) : ∀ r∈xs++ys,P r := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem allMidRows_checked (r : ExactMiddleRow) (hr : r∈allMidRows) : r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := by
  have h0 : ∀ r∈rows100,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows100_good r hr),of_decide_eq_true (List.all_eq_true.mp rows100_source r hr)⟩
  have h1 : ∀ r∈rows101,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows101_good r hr),of_decide_eq_true (List.all_eq_true.mp rows101_source r hr)⟩
  have h2 : ∀ r∈rows102,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows102_good r hr),of_decide_eq_true (List.all_eq_true.mp rows102_source r hr)⟩
  have h3 : ∀ r∈rows103,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows103_good r hr),of_decide_eq_true (List.all_eq_true.mp rows103_source r hr)⟩
  have h4 : ∀ r∈rows104,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows104_good r hr),of_decide_eq_true (List.all_eq_true.mp rows104_source r hr)⟩
  have h5 : ∀ r∈rows105,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows105_good r hr),of_decide_eq_true (List.all_eq_true.mp rows105_source r hr)⟩
  have h6 : ∀ r∈rows106,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows106_good r hr),of_decide_eq_true (List.all_eq_true.mp rows106_source r hr)⟩
  have h7 : ∀ r∈rows107,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows107_good r hr),of_decide_eq_true (List.all_eq_true.mp rows107_source r hr)⟩
  have h8 : ∀ r∈rows108,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows108_good r hr),of_decide_eq_true (List.all_eq_true.mp rows108_source r hr)⟩
  have h9 : ∀ r∈rows109,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows109_good r hr),of_decide_eq_true (List.all_eq_true.mp rows109_source r hr)⟩
  have h10 : ∀ r∈rows110,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows110_good r hr),of_decide_eq_true (List.all_eq_true.mp rows110_source r hr)⟩
  have h11 : ∀ r∈rows111,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows111_good r hr),of_decide_eq_true (List.all_eq_true.mp rows111_source r hr)⟩
  have h12 : ∀ r∈rows112,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows112_good r hr),of_decide_eq_true (List.all_eq_true.mp rows112_source r hr)⟩
  have h13 : ∀ r∈rows113,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows113_good r hr),of_decide_eq_true (List.all_eq_true.mp rows113_source r hr)⟩
  have h14 : ∀ r∈rows114,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows114_good r hr),of_decide_eq_true (List.all_eq_true.mp rows114_source r hr)⟩
  have h15 : ∀ r∈rows115,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows115_good r hr),of_decide_eq_true (List.all_eq_true.mp rows115_source r hr)⟩
  have h16 : ∀ r∈rows116,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows116_good r hr),of_decide_eq_true (List.all_eq_true.mp rows116_source r hr)⟩
  have h17 : ∀ r∈rows117,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows117_good r hr),of_decide_eq_true (List.all_eq_true.mp rows117_source r hr)⟩
  have h18 : ∀ r∈rows118,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows118_good r hr),of_decide_eq_true (List.all_eq_true.mp rows118_source r hr)⟩
  have h19 : ∀ r∈rows119,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows119_good r hr),of_decide_eq_true (List.all_eq_true.mp rows119_source r hr)⟩
  have h20 : ∀ r∈rows120,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows120_good r hr),of_decide_eq_true (List.all_eq_true.mp rows120_source r hr)⟩
  have h21 : ∀ r∈rows121,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows121_good r hr),of_decide_eq_true (List.all_eq_true.mp rows121_source r hr)⟩
  have h22 : ∀ r∈rows122,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows122_good r hr),of_decide_eq_true (List.all_eq_true.mp rows122_source r hr)⟩
  have h23 : ∀ r∈rows123,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows123_good r hr),of_decide_eq_true (List.all_eq_true.mp rows123_source r hr)⟩
  have h24 : ∀ r∈rows124,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows124_good r hr),of_decide_eq_true (List.all_eq_true.mp rows124_source r hr)⟩
  have h25 : ∀ r∈rows125,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows125_good r hr),of_decide_eq_true (List.all_eq_true.mp rows125_source r hr)⟩
  have h26 : ∀ r∈rows126,r.good MiddlePrefixHigh.allHigh.toArray ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows126_good r hr),of_decide_eq_true (List.all_eq_true.mp rows126_source r hr)⟩
  exact (appendChecked h0 (appendChecked h1 (appendChecked h2 (appendChecked h3 (appendChecked h4 (appendChecked h5 (appendChecked h6 (appendChecked h7 (appendChecked h8 (appendChecked h9 (appendChecked h10 (appendChecked h11 (appendChecked h12 (appendChecked h13 (appendChecked h14 (appendChecked h15 (appendChecked h16 (appendChecked h17 (appendChecked h18 (appendChecked h19 (appendChecked h20 (appendChecked h21 (appendChecked h22 (appendChecked h23 (appendChecked h24 (appendChecked h25 (h26))))))))))))))))))))))))))) r hr
end Second.Frames.ExactMiddleRow
