import SpectralChen.Clocks.GlobalLaneQuote
import SpectralChen.Transfer.GlobalResolventGuarded

/-! From a parallel machine calculation to two signed bounds. -/
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.SignedStep

def val (x : ℕ) : ℝ := (x:ℝ)/S

def view (n : ℕ) (cap : ℝ) (X : Pair) : Bounds := fun k =>
  if k < n then (val (lane X.u k),min cap (val (lane X.d k))) else (0,0)

variable {X Y : Pair} {cap w H : ℝ} {x y n c a j k : ℕ}

theorem positive : (0:ℝ) < S := Nat.cast_pos.mpr spos
theorem val_nonneg (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg _) positive.le
theorem val_mono (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) positive.le

theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (val_mono h)]
  · rw [min_eq_right h,min_eq_right (val_mono h)]

theorem val_up (x a : ℕ) : val a * val x ≤ val (up x a) := by
  have h : x*a ≤ S * up x a := by
    unfold up
    have hh := Nat.lt_mul_div_succ (x*a+(S-1)) spos
    rw [Nat.mul_add,Nat.mul_one] at hh
    have := spos
    omega
  have hs := positive
  unfold val
  field_simp
  rw [mul_comm (a:ℝ) (x:ℝ)]
  exact_mod_cast h

theorem val_inc (a x y : ℕ) :
    bump (val a) (val x) (val y) ≤ val (inc a x y) := by
  have hi := val_up (x+y) a
  unfold val at hi
  rw [Nat.cast_add,add_div] at hi
  unfold bump
  rw [inc]
  unfold val
  rw [Nat.cast_add,add_div]
  exact add_le_add le_rfl hi

theorem view_valid (n : ℕ) (hc : 0 ≤ cap) (X : Pair) : Valid cap (view n cap X) := by
  intro k
  unfold view
  split
  · exact ⟨val_nonneg _,le_min hc (val_nonneg _),min_le_left _ _⟩
  · exact ⟨le_rfl,le_rfl,hc⟩

theorem view_at (cap : ℝ) (X : Pair) (hk : k < n) : view n cap X k =
    (val (lane X.u k),min cap (val (lane X.d k))) := ite_eq_left hk

theorem view_move (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hce : cap ≤ val c) (hk : k < n) (j : ℕ) :
    block cap (val a) j (view n cap X) (view n cap Y) k ≤
      view n cap (step n c a j X Y) k := by
  rw [view_at _ _ hk,block,view_at _ X hk,view_at _ Y (Nat.lt_of_le_of_lt (Nat.sub_le k j) hk),
    lane_step_u hx hy hc ha hk,lane_step_d hx hy hc ha hk]
  have h : 0 ≤ val a := val_nonneg _
  by_cases hj : j ≤ k
  · simp only [ite_eq_left hj,val_min]
    constructor
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (min_le_right _ _)) h)).trans (val_inc _ _ _)
    · apply le_min (min_le_left _ _)
      refine le_min ((min_le_left _ _).trans hce) ?_
      apply (min_le_right _ _).trans
      exact (add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left
        (add_le_add (min_le_right _ _) le_rfl) h)).trans (val_inc _ _ _)
  · simp only [ite_eq_right hj]
    constructor
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hce) h)).trans (val_inc _ _ _)
    · exact le_min le_rfl hce

theorem view_step (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S)
    (hce : cap ≤ val c) (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (j : ℕ) :
    Guards w H (SignedStep.step cap (val a) j (view n cap X))
      (view n cap (step n c a j X X)) :=
  fun k hk => view_move hx hx.wide hc ha hce (hmax k hk) j

#print axioms view_step
end SpectralChen.Lanes
