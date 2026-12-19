import SpectralChen.Clocks.GlobalLaneChoice

/-! Verified upper rounding. The denominator is a power of two. -/
namespace SpectralChen.Lanes

def S := 2^52
def lim := 2^96
def ok (n x : Nat) : Bool := (x &&& fill n (lim-1)) == x
def Fits (n x : Nat) : Prop := ∀ i < n, lane x i < lim
def up (x a : Nat) := (x*a+(S-1))/S
def scale (n x a : Nat) := down n 52 (x*a+fill n (S-1))
def rise (n a x y : Nat) := x + scale n (x+y) a
def inc (a x y : Nat) := x + up (x+y) a

variable {x y i j a b n c M : Nat}
theorem spos : 0 < S := by decide
theorem slim : S < lim := by decide
theorem lguard : lim < guard := by decide
theorem lB : lim < B := by decide

theorem ok_spec (h : ok n x = true) : Fits n x := by
  have he : x &&& fill n (lim-1) = x := beq_iff_eq.mp h
  intro i hi
  have hh := congrArg (fun u => lane u i) he
  change lane (x &&& fill n (lim-1)) i = lane x i at hh
  rw [lane_and,lane_fill hi (by decide : lim-1 < B),lim,
    Nat.and_two_pow_sub_one_eq_mod] at hh
  have hl := Nat.mod_lt (lane x i) (Nat.two_pow_pos 96)
  rw [hh] at hl
  exact hl

theorem Fits.small (hx : Fits n x) : Small n x :=
  fun _ hi => Nat.lt_trans (hx _ hi) lguard

theorem fits_fill (n : Nat) (hc : c < lim) : Fits n (fill n c) := by
  intro i hi
  rwa [lane_fill hi (Nat.lt_trans hc lB)]

theorem Fits.slide (hx : Fits n x) (j : Nat) (hc : c < lim) :
    Fits n (Lanes.slide j c x) := by
  intro i hi
  rw [lane_slide (Nat.lt_trans hc lB)]
  split
  · exact hx _ (by omega)
  · exact hc

theorem lane_scale (hi : i < n) (h : ∀ j < n, lane x j*a+(S-1) < B) :
    lane (scale n x a) i = up (lane x i) a := by
  have hm : ∀ j < n, lane x j*a < B := by intro j hj; have := h j hj; omega
  have hs : ∀ j < n, lane (x*a) j + lane (fill n (S-1)) j < B := by
    intro j hj
    rw [lane_mul hj hm,lane_fill hj (by decide : S-1 < B)]
    exact h j hj
  rw [scale,lane_down hi (by decide),lane_add hi hs,lane_mul hi hm,
    lane_fill hi (by decide : S-1 < B)]
  rfl

theorem up_le (ha : a ≤ S) (x : Nat) : up x a ≤ x := by
  have hh := Nat.mul_le_mul_left x ha
  have := spos
  apply Nat.le_of_lt_succ
  rw [up,Nat.div_lt_iff_lt_mul spos,Nat.succ_mul]
  omega

theorem up_mono (h : x ≤ y) (a : Nat) : up x a ≤ up y a :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

theorem rise_spec (hx : ∀ j < n, lane x j < 8*lim)
    (hy : ∀ j < n, lane y j < 8*lim) (ha : a ≤ S) (hi : i < n) :
    lane (rise n a x y) i = inc a (lane x i) (lane y i) := by
  have h₁ : ∀ j < n, lane x j + lane y j < B := by
    intro j hj
    exact Nat.lt_trans (Nat.add_lt_add (hx j hj) (hy j hj)) (by decide)
  have h₂ : ∀ j < n, lane (x+y) j*a + (S-1) < B := by
    intro j hj
    rw [lane_add hj h₁]
    have hh := Nat.mul_le_mul (Nat.le_of_lt (Nat.add_lt_add (hx j hj) (hy j hj))) ha
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hh _) (by decide)
  have h₃ : ∀ j < n, lane x j + lane (scale n (x+y) a) j < B := by
    intro j hj
    rw [lane_scale hj h₂,lane_add hj h₁]
    have hh := Nat.le_trans (up_le ha _) (Nat.le_of_lt (Nat.add_lt_add (hx j hj) (hy j hj)))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (hx j hj)) hh) (by decide)
  rw [rise,lane_add hi h₃,lane_scale hi h₂,lane_add hi h₁]
  rfl

theorem fits_inc (ha : a ≤ S) (hx : x < lim) (hy : y < lim) :
    inc a x y < 3*lim := by
  unfold inc
  have := up_le ha (x+y)
  omega

theorem upper_inc (ha : a ≤ S) (hx : x < lim) (hy : y < 3*lim) :
    inc a x y < 5*lim := by
  unfold inc
  have := up_le ha (x+y)
  omega

theorem fits_wide (hx : Fits n x) (i : Nat) (hi : i < n) : lane x i < 8*lim := by
  have := hx i hi
  omega

end SpectralChen.Lanes
