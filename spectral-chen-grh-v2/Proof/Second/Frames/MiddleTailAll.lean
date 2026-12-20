import Second.Frames.MiddleTailBundle00
import Second.Frames.MiddleTailBundle01
namespace Second.Frames.TailMiddleRow
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
def allTailRows : List TailMiddleRow := rows00 ++ (rows01 ++ (rows02 ++ (rows03 ++ (rows04 ++ (rows05 ++ (rows06 ++ rows07))))))
private theorem appendChecked {P : TailMiddleRow→Prop} {xs ys : List TailMiddleRow} (hx : ∀ r∈xs,P r) (hy : ∀ r∈ys,P r) : ∀ r∈xs++ys,P r := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem allTailRows_checked (r : TailMiddleRow) (hr : r∈allTailRows) : r.good ∧ r.sourceGood := by
  have h0 : ∀ r∈rows00,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows00_good r hr),of_decide_eq_true (List.all_eq_true.mp rows00_source r hr)⟩
  have h1 : ∀ r∈rows01,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows01_good r hr),of_decide_eq_true (List.all_eq_true.mp rows01_source r hr)⟩
  have h2 : ∀ r∈rows02,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows02_good r hr),of_decide_eq_true (List.all_eq_true.mp rows02_source r hr)⟩
  have h3 : ∀ r∈rows03,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows03_good r hr),of_decide_eq_true (List.all_eq_true.mp rows03_source r hr)⟩
  have h4 : ∀ r∈rows04,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows04_good r hr),of_decide_eq_true (List.all_eq_true.mp rows04_source r hr)⟩
  have h5 : ∀ r∈rows05,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows05_good r hr),of_decide_eq_true (List.all_eq_true.mp rows05_source r hr)⟩
  have h6 : ∀ r∈rows06,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows06_good r hr),of_decide_eq_true (List.all_eq_true.mp rows06_source r hr)⟩
  have h7 : ∀ r∈rows07,r.good ∧ r.sourceGood := fun r hr=>⟨of_decide_eq_true (List.all_eq_true.mp rows07_good r hr),of_decide_eq_true (List.all_eq_true.mp rows07_source r hr)⟩
  exact (appendChecked h0 (appendChecked h1 (appendChecked h2 (appendChecked h3 (appendChecked h4 (appendChecked h5 (appendChecked h6 (h7)))))))) r hr
end Second.Frames.TailMiddleRow

