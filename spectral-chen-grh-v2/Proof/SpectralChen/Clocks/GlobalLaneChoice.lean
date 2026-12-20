import SpectralChen.Clocks.GlobalLaneBits

/-! Per-coordinate comparison, all-row tests, and the minimum of two prices. -/
namespace SpectralChen.Lanes

def guard := 2^159
def Small (n x : Nat) := ∀ i < n, lane x i < guard
def flags (n x y : Nat) := down n 159 (fill n guard + x - clip n y)
def mask (n x y : Nat) := flags n x y * (B-1)
def choose (n m x y : Nat) :=
  (m &&& x) + ((fill n (B-1) - m) &&& y)
def meet (n x y : Nat) := choose n (mask n x y) y x
def below (n x y : Nat) : Bool := flags n y x == rows n

variable {x y i n : Nat}

theorem guard_lt : guard < B := by decide
theorem guard_sum : B = guard + guard := by decide

theorem lane_flags (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (flags n x y) i = if lane y i ≤ lane x i then 1 else 0 := by
  have hs : ∀ j < n, lane (fill n guard) j + lane x j < B := by
    intro j hj
    rw [lane_fill hj guard_lt,guard_sum]
    exact Nat.add_lt_add_left (hx j hj) _
  have he : ∀ j < n, lane (clip n y) j ≤ lane (fill n guard + x) j := by
    intro j hj
    rw [lane_clip hj,lane_add hj hs,lane_fill hj guard_lt]
    have hl := hy j hj
    omega
  rw [flags,lane_down hi (by decide),lane_sub hi (lanes_le (clip_lt _ _) he) he,
    lane_add hi hs,lane_clip hi,lane_fill hi guard_lt]
  change (guard + lane x i - lane y i)/guard = _
  have h₁ := hx i hi
  have h₂ := hy i hi
  split
  · have hp : 0 < guard := by decide
    have ht : 1 ≤ (guard + lane x i - lane y i)/guard := by
      rw [Nat.le_div_iff_mul_le hp,Nat.one_mul]; omega
    have hh : (guard + lane x i - lane y i)/guard < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp,Nat.two_mul]; omega
    omega
  · exact Nat.div_eq_of_lt (by omega)

theorem lane_mask (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (mask n x y) i = if lane y i ≤ lane x i then B-1 else 0 := by
  have hs : ∀ j < n, lane (flags n x y) j * (B-1) < B := by
    intro j hj
    rw [lane_flags hx hy hj]
    have := bp
    split <;> simp <;> omega
  rw [mask,lane_mul hi hs,lane_flags hx hy hi]
  split <;> simp

theorem flags_lt (n x y : Nat) : flags n x y < B^n := by
  unfold flags down
  exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) (fill_lt _ guard_lt_small)
where
  guard_lt_small : 2 ^ (width - 159) - 1 < B := by decide

theorem mask_lt (n x y : Nat) : mask n x y < B^n := by
  have ht : flags n x y ≤ rows n := by
    unfold flags down
    have h : 2 ^ (width - 159) - 1 = 1 := by decide
    rw [h,show fill n 1 = rows n by simp [fill]]
    exact Nat.and_le_right ..
  have hh := Nat.mul_le_mul_right (B-1) ht
  rw [rows_mul] at hh
  unfold mask
  have := bn n
  omega

theorem lane_top (x i : Nat) : (B-1) &&& lane x i = lane x i := by
  rw [Nat.and_comm,B,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (lane_lt _ _)

theorem lane_choose {m : Nat} (hm : m < B^n)
    (hf : ∀ i < n, lane m i = B-1 ∨ lane m i = 0) (x y : Nat) (hi : i < n) :
    lane (choose n m x y) i = if lane m i = B-1 then lane x i else lane y i := by
  have hp := bo
  have ht : B-1 < B := by omega
  have hh : ∀ j < n, lane m j ≤ lane (fill n (B-1)) j := by
    intro j hj
    rw [lane_fill hj ht]
    have := lane_lt m j
    omega
  have he := lanes_le hm hh
  have h : ∀ j < n, lane (m &&& x) j + lane ((fill n (B-1) - m) &&& y) j < B := by
    intro j hj
    rw [lane_and,lane_and,lane_sub hj he hh,lane_fill hj ht]
    rcases hf j hj with t|t
    · rw [t,Nat.sub_self,lane_top,Nat.zero_and,Nat.add_zero]
      exact lane_lt _ _
    · rw [t,Nat.sub_zero,lane_top,Nat.zero_and,Nat.zero_add]
      exact lane_lt _ _
  rw [choose,lane_add hi h,lane_and,lane_and,lane_sub hi he hh,lane_fill hi ht]
  rcases hf i hi with t|t
  · rw [t,Nat.sub_self,lane_top,Nat.zero_and,Nat.add_zero,ite_eq_left rfl]
  · rw [t,Nat.sub_zero,lane_top,Nat.zero_and,Nat.zero_add,ite_eq_right (by omega : 0 ≠ B-1)]

theorem lane_meet (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (meet n x y) i = min (lane x i) (lane y i) := by
  have h : ∀ j < n, lane (mask n x y) j = B-1 ∨ lane (mask n x y) j = 0 := by
    intro j hj
    rw [lane_mask hx hy hj]
    split <;> simp
  rw [meet,lane_choose (mask_lt ..) h _ _ hi,lane_mask hx hy hi]
  have := bo
  split <;> split <;> omega

theorem below_spec (hx : Small n x) (hy : Small n y) (h : below n x y = true)
    (hi : i < n) : lane x i ≤ lane y i := by
  have he := (beq_iff_eq.mp h : flags n y x = rows n)
  have hh := lane_flags hy hx hi
  rw [he,lane_rows hi] at hh
  split at hh <;> omega

end SpectralChen.Lanes
