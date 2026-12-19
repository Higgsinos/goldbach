import SpectralChen.Clocks.GlobalLaneRun

/-! The finite Picard sweeps start at a supersolution. Each further
sweep is a componentwise improvement. -/
namespace SpectralChen.Lanes
variable {n j c a x y : Nat} {X Y Z : Pair}

def Pair.le (n : Nat) (X Y : Pair) : Prop :=
  ∀ i < n, lane X.u i ≤ lane Y.u i ∧ lane X.d i ≤ lane Y.d i

theorem inc_mono (h : x ≤ y) (a b : Nat) : inc a b x ≤ inc a b y :=
  Nat.add_le_add_left (up_mono (Nat.add_le_add_left h _) _) _

theorem step_mono (hx : X.bounded n) (hy : Y.wide n) (hz : Z.wide n) (hc : c < lim)
    (ha : a ≤ S) (h : Pair.le n Y Z) (j : Nat) :
    Pair.le n (step n c a j X Y) (step n c a j X Z) := by
  intro i hi
  rw [lane_step_u hx hy hc ha hi,lane_step_u hx hz hc ha hi,lane_step_d hx hy hc ha hi,
    lane_step_d hx hz hc ha hi]
  have hh := h (i-j) (by omega)
  split
  · exact ⟨inc_mono hh.2 _ _,by have h := inc_mono hh.1 a (lane X.d i); omega⟩
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem step_top (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j : Nat) :
    Pair.le n (step n c a j X (top n c a X)) (top n c a X) := by
  intro i hi
  have hy := top_wide hx hc ha
  rw [lane_step_u hx hy hc ha hi,lane_step_d hx hy hc ha hi,lane_top_u hx hc ha hi,
    lane_top_d hc hi,lane_top_d hc (Nat.lt_of_le_of_lt (Nat.sub_le _ j) hi)]
  split <;> omega

theorem cross_le (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S) (j m : Nat) :
    Pair.le n (step n c a j X (cross n c a j X m)) (cross n c a j X m) := by
  induction m with
  | zero => exact step_top hx hc ha _
  | succ m ih =>
    rw [cross]
    exact step_mono hx (step_wide hx (cross_wide hx hc ha _ _) hc ha _)
      (cross_wide hx hc ha _ _) hc ha ih _

end SpectralChen.Lanes
