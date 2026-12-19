import SpectralChen.Clocks.GlobalLaneRun

/-! Simultaneous quotation of the two spectral exponentials. -/
namespace SpectralChen.Lanes
variable {n A D fast slow i j r x y : Nat} {X : Pair}

def E := 2^60
def quote (n A D fast slow : Nat) :=
  down n 60 (fast*A+slow*D+fill n (E-1))

theorem lane_quote (hi : i < n) (hA : A < 2^98) (hD : D < 2^98)
    (hf : ∀ k < n, lane fast k ≤ E) (hs : ∀ k < n, lane slow k ≤ E) :
    lane (quote n A D fast slow) i =
      (A*lane fast i+D*lane slow i+(E-1))/E := by
  have h₁ : ∀ j < n, lane fast j*A < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hf j hj) (Nat.le_of_lt hA)) (by decide)
  have h₂ : ∀ j < n, lane slow j*D < B := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (hs j hj) (Nat.le_of_lt hD)) (by decide)
  have h₃ : ∀ j < n, lane (fast*A) j + lane (slow*D) j ≤ E*2^98 + E*2^98 := by
    intro j hj
    rw [lane_mul hj h₁,lane_mul hj h₂]
    exact Nat.add_le_add (Nat.mul_le_mul (hf j hj) (Nat.le_of_lt hA))
      (Nat.mul_le_mul (hs j hj) (Nat.le_of_lt hD))
  have h₄ : ∀ j < n, lane (fast*A) j + lane (slow*D) j < B :=
    fun j hj => Nat.lt_of_le_of_lt (h₃ j hj) (by decide)
  have h₅ : ∀ j < n, lane (fast*A+slow*D) j + lane (fill n (E-1)) j < B := by
    intro j hj
    rw [lane_add hj h₄,lane_fill hj (by decide : E-1 < B)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (h₃ j hj) _) (by decide)
  rw [quote,lane_down hi (by decide),lane_add hi h₅,lane_add hi h₄,lane_mul hi h₁,
      lane_mul hi h₂,lane_fill hi (by decide : E-1 < B),Nat.mul_comm A,Nat.mul_comm D]
  rfl

theorem quote_small (n A D fast slow : Nat) : Small n (quote n A D fast slow) := by
  intro i hi
  rw [quote,lane_down hi (by decide),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_of_lt_of_le (lane_lt _ _) (by decide)

theorem clip_eq (n x : Nat) : clip n x = x % B^n := by
  rw [clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  rfl

theorem lane_merge (x y i j : Nat) :
    lane (clip j x + (y-clip j y)) i = if j ≤ i then lane y i else lane x i := by
  have h : y-clip j y = B^j * (y/B^j) := by
    rw [clip_eq]
    have := Nat.mod_add_div y (B^j)
    omega
  rw [h]
  split
  · rename_i he
    rw [lane,show B^i = B^j*B^(i-j) by rw [←Nat.pow_add,Nat.add_sub_of_le he],
        ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (bn _),
        Nat.div_eq_of_lt (clip_lt _ _),Nat.zero_add,Nat.div_div_eq_div_mul,
        ←Nat.pow_add,Nat.add_sub_of_le he]
    rfl
  · have hl : i < j := by omega
    rw [←lane_clip hl,clip_eq j (clip _ _ + _),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (clip_lt j x),lane_clip hl]

theorem lane_head (hi : i < n) (hx : X.wide n) (hr : Small n r) (j : Nat) :
    lane (head n j r X).u i = (if j ≤ i then min (lane X.u i) (lane r i) else lane X.u i) ∧
    lane (head n j r X).d i = (if j ≤ i then min (lane X.d i) (lane r i) else lane X.d i) := by
  have hu : Small n X.u := fun k hk => Nat.lt_trans (hx.1 k hk) (by decide)
  have h₁ := lane_merge X.u (meet n X.u r) i j
  have h₂ := lane_merge X.d (meet n X.d r) i j
  rw [lane_meet hu hr hi] at h₁
  rw [lane_meet hx.2.small hr hi] at h₂
  exact ⟨h₁,h₂⟩

end SpectralChen.Lanes
