import SpectralChen.Clocks.GlobalLaneTables

/-! Apply a weight to each fixed-width digit.  A balanced split keeps
the running stack logarithmic in the number of digits. -/
namespace SpectralChen.Lanes

def byLane (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,i,x => f i (clip 1 x)
  | h+1,i,x =>
    let m := 2^h
    clip m (byLane f h i (clip m x)) +
      (byLane f h (i+m) (x >>> (width*m)) <<< (width*m))

variable {i j h x n : Nat}

theorem join_digits (a b m i : Nat) :
    lane (clip m a + (b <<< (width*m))) i =
      if i < m then lane a i else lane b (i-m) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm b]
  change lane (clip m a + B^m*b) i = _
  split
  · rename_i hi
    rw [←lane_clip hi,clip_eq m (clip m a + _),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (clip_lt m a),lane_clip hi]
  · rename_i hi
    rw [lane,show B^i = B^m*B^(i-m) by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)],
      ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (bn _),
      Nat.div_eq_of_lt (clip_lt m a),Nat.zero_add]
    rfl

theorem high_digits (x i m : Nat) :
    lane (x >>> (width*m)) i = lane x (m+i) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,lane,lane,Nat.div_div_eq_div_mul,Nat.pow_add]
  rfl

theorem byLane_spec {f : Nat → Nat → Nat} (hj : j < 2^h)
    (hb : f (i+j) (lane x j) < B) :
    lane (byLane f h i x) j = f (i+j) (lane x j) := by
  induction h generalizing i j x with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    rw [Nat.add_zero,lane_zero] at hb
    rw [byLane,lane_zero,clip_eq,Nat.pow_one,Nat.mod_eq_of_lt hb,lane_zero,Nat.add_zero]
  | succ h ih =>
    rw [Nat.pow_succ] at hj
    rw [byLane,join_digits]
    split
    · rename_i he
      exact (ih he (by rwa [lane_clip he])).trans (by rw [lane_clip he])
    · rename_i he
      have hle : 2^h ≤ j := by omega
      rw [ih (show j-2^h < 2^h by omega),high_digits,Nat.add_sub_of_le hle,
        Nat.add_assoc,Nat.add_sub_of_le hle]
      rwa [high_digits,Nat.add_sub_of_le hle,Nat.add_assoc,Nat.add_sub_of_le hle]

def falling (n m x : Nat) :=
  byLane (fun i a => ((m-i)*a+2047)/2048) (Nat.log2 n+1) 0 x

theorem falling_spec {m : Nat} (hm : m ≤ 2048) (hx : ∀ j < n, lane x j ≤ E)
    (hj : j < n) :
    lane (falling n m x) j = ((m-j)*lane x j+2047)/2048 ∧ lane (falling n m x) j ≤ E := by
  have h : ((m-j)*lane x j+2047)/2048 ≤ E := by
    have := Nat.mul_le_mul ((Nat.sub_le m j).trans hm) (hx j hj)
    omega
  have hh : j < 2^(Nat.log2 n+1) := Nat.lt_trans hj (Nat.lt_log2_self)
  rw [falling,byLane_spec hh (by simp only [Nat.zero_add]; exact Nat.lt_of_le_of_lt h (by decide))]
  exact ⟨by simp,by simpa⟩

end SpectralChen.Lanes
