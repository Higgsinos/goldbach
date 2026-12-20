import SpectralChen.Clocks.GlobalLanes

/-! Shifts, truncation and Boolean operations on packed natural numbers. -/
namespace SpectralChen.Lanes

def clip (n x : Nat) := x &&& ((1 <<< (width*n))-1)
def down (n r x : Nat) := (x >>> r) &&& fill n (2^(width-r)-1)
def slide (j c x : Nat) := (x <<< (width*j)) + fill j c

variable {x y r i j n c : Nat}

theorem mask_test (x i k : Nat) :
    (lane x i).testBit k = (decide (k < width) && x.testBit (width*i+k)) := by
  rw [lane,B,← Nat.pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.add_comm k]

theorem lane_and (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mask_test,Nat.testBit_and,Nat.testBit_and,mask_test,mask_test]
  cases decide (k < width) <;> simp

theorem lane_clip (hi : i < n) (x : Nat) : lane (clip n x) i = lane x i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      mask_test,mask_test,Nat.testBit_mod_two_pow]
  by_cases hk : k < width
  · have h := Nat.mul_le_mul_left width hi
    rw [Nat.mul_succ] at h
    have hh : width*i+k < width*n := by omega
    simp [hh]
  · simp [hk]

theorem clip_lt (n x : Nat) : clip n x < B^n := by
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.pow_mul]
  exact Nat.mod_lt _ (bn _)

theorem lane_down (hi : i < n) (hr : r ≤ width) (x : Nat) :
    lane (down n r x) i = lane x i / 2^r := by
  have hw : 2^(width-r)-1 < B := by
    have hp := Nat.two_pow_pos (width-r)
    have hm : 2^(width-r) ≤ B := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  rw [down,lane_and,lane_fill hi hw,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,mask_test,Nat.testBit_shiftRight,
    Nat.testBit_div_two_pow,mask_test]
  by_cases hl : k+r < width
  · have ht : k < width-r := by omega
    have ht' : k < width := by omega
    rw [show r+(width*i+k) = width*i+(k+r) by omega]
    simp [ht,ht',hl]
  · have ht : ¬k < width-r := by omega
    simp [ht,hl]

theorem lane_lt (x i : Nat) : lane x i < B := Nat.mod_lt _ bp

theorem lanes_le (hx : x < B^n) (h : ∀ i < n, lane x i ≤ lane y i) : x ≤ y := by
  induction n generalizing x y with
  | zero => simp at hx; omega
  | succ n ih =>
    have hh : x / B ≤ y / B := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul bp,← Nat.pow_succ]
        exact hx
      intro i hi
      rw [← lane_succ,←lane_succ]
      exact h (i+1) (Nat.succ_lt_succ hi)
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [lane_zero,lane_zero] at h0
    have h1 := Nat.add_le_add h0 (Nat.mul_le_mul_left B hh)
    rwa [Nat.mod_add_div,Nat.mod_add_div] at h1

theorem fill_lt (n : Nat) (hc : c < B) : fill n c < B^n := by
  have hh := Nat.mul_le_mul_left (rows n) (show c ≤ B-1 by omega)
  rw [rows_mul] at hh
  have := bn n
  unfold fill
  omega

theorem lane_slide_low (hl : i < j) (hc : c < B) (x : Nat) :
    lane (slide j c x) i = c := by
  have hu : lane (slide j c x) i = lane (fill j c) i := by
    rw [← lane_clip hl,← lane_clip (x:=fill j c) hl]
    simp only [clip,slide,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_add_mod_self_right]
  rw [hu,lane_fill hl hc]

theorem lane_slide_high (hl : j ≤ i) (hc : c < B) (x : Nat) :
    lane (slide j c x) i = lane x (i-j) := by
  rw [slide,Nat.shiftLeft_eq,Nat.pow_mul,← show B = 2^width from rfl,
    Nat.add_comm,lane,show B^i = B^j*B^(i-j) by
      rw [← Nat.pow_add,Nat.add_sub_of_le hl],
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (bn _),
    Nat.div_eq_of_lt (fill_lt j hc),Nat.zero_add]
  rfl

theorem lane_slide (hc : c < B) (j x i : Nat) :
    lane (slide j c x) i = if j ≤ i then lane x (i-j) else c := by
  split
  · exact lane_slide_high (by assumption) hc _
  · exact lane_slide_low (by omega) hc _

end SpectralChen.Lanes
