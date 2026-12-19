import Std

/-! Specialization of SpectralChen.GlobalLanes, GlobalLaneBits and
GlobalLaneChoice to 88-bit lanes, for the residue polynomials. -/
namespace SignedReflection.Reciprocal.Micro.Cmp

variable {x y i j k n a b c r : Nat}

def width := 88
def B := 2^width
def lane (x i : Nat) : Nat := x / B^i % B
def rows (n : Nat) : Nat := ((1 <<< (width*n))-1)/(B-1)
def fill (n c : Nat) := rows n * c

theorem bp : 0 < B := Nat.two_pow_pos _
theorem bo : 1 < B := by decide
theorem bn (i : Nat) : 0 < B^i := Nat.pow_pos bp



theorem lane_zero (x : Nat) : lane x 0 = x % B := by simp [lane]
theorem lane_succ (x i : Nat) : lane x (i+1) = lane (x/B) i := by
  rw [lane,lane,Nat.pow_succ,Nat.mul_comm (B^i),Nat.div_div_eq_div_mul]

theorem add_div_eq (h : ∀ j < i, lane x j + lane y j < B) :
    (x+y) / B^i = x / B^i + y / B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have hv : (x / B^i % B) + (y / B^i % B) < B := h i (Nat.lt_succ_self _)
    have aux (p q : Nat) (hs : p % B + q % B < B) : (p+q)/B = p/B + q/B := by
      have he : p+q = (p%B+q%B)+B*(p/B+q/B) := by
        rw [Nat.mul_add,Nat.add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hs,Nat.zero_add]
    exact aux _ _ hv

theorem lane_add (hi : i < n) (h : ∀ j < n, lane x j + lane y j < B) :
    lane (x+y) i = lane x i + lane y i := by
  rw [lane,add_div_eq (fun j hj => h j (Nat.lt_trans hj hi)),Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i hi)

theorem mul_div_eq (h : ∀ j < i, lane x j * c < B) :
    x*c / B^i = x / B^i * c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have aux (p : Nat) (hh : p%B*c < B) : p*c/B = p/B*c := by
      have he : p*c = p%B*c + B*(p/B*c) := by
        rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hh,Nat.zero_add]
    exact aux _ (h i (Nat.lt_succ_self _))

theorem lane_mul (hi : i < n) (h : ∀ j < n, lane x j * c < B) :
    lane (x*c) i = lane x i * c := by
  rw [lane,mul_div_eq (fun j hj => h j (Nat.lt_trans hj hi))]
  have aux (p : Nat) (hh : p%B*c < B) : p*c%B = p%B*c := by
    have he : p*c = p%B*c + B*(p/B*c) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  exact aux _ (h i hi)

theorem sub_div_eq (h : ∀ j < i, lane y j ≤ lane x j) :
    (x-y) / B^i = x / B^i - y / B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    have aux (p q : Nat) (hs : q%B ≤ p%B) : (p-q)/B = p/B-q/B := by
      by_cases hv : p/B < q/B
      · have hp : p ≤ q := by
          apply Nat.le_of_not_gt
          intro hh
          exact (Nat.not_le.mpr hv) (Nat.div_le_div_right (Nat.le_of_lt hh))
        rw [Nat.sub_eq_zero_of_le hp,Nat.zero_div,Nat.sub_eq_zero_of_le (Nat.le_of_lt hv)]
      have he : p-q = p%B-q%B+B*(p/B-q/B) := by
        rw [Nat.mul_sub]
        have hh := Nat.mul_le_mul_left B (Nat.le_of_not_gt hv)
        have h₁ := Nat.mod_add_div p B
        have h₂ := Nat.mod_add_div q B
        omega
      rw [he,Nat.add_mul_div_left _ _ bp,
        Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p bp)),Nat.zero_add]
    exact aux _ _ (h i (Nat.lt_succ_self _))

theorem lane_sub (hi : i < n) (hxy : y ≤ x) (h : ∀ j < n, lane y j ≤ lane x j) :
    lane (x-y) i = lane x i - lane y i := by
  rw [lane,sub_div_eq (fun j hj => h j (Nat.lt_trans hj hi))]
  have aux (p q : Nat) (hle : q ≤ p) (hs : q%B ≤ p%B) :
      (p-q)%B = p%B-q%B := by
    have he : p-q = p%B-q%B+B*(p/B-q/B) := by
      rw [Nat.mul_sub]
      have hh := Nat.mul_le_mul_left B (Nat.div_le_div_right (c:=B) hle)
      have h₁ := Nat.mod_add_div p B
      have h₂ := Nat.mod_add_div q B
      omega
    rw [he,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p bp))]
  exact aux _ _ (Nat.div_le_div_right hxy) (h i hi)

theorem rows_eq (n : Nat) : rows n = (B^n-1)/(B-1) := by
  rw [rows,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  rfl

theorem rows_mul (n : Nat) : rows n * (B-1) = B^n-1 := by
  induction n with
  | zero => simp [rows_eq]
  | succ n ih =>
    have hB := bp
    have hn : 0 < B^n := bn n
    have h : B^(n+1)-1 = (1+B*rows n)*(B-1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,Nat.mul_sub,Nat.mul_one,Nat.pow_succ,
        Nat.mul_comm (B^n)]
      have hle := Nat.le_mul_of_pos_right B hn
      omega
    rw [rows_eq,h,Nat.mul_div_cancel _ (by have := bo; omega)]

theorem rows_succ (n : Nat) : rows (n+1) = 1+B*rows n := by
  have hB := bp
  have hn : 0 < B^n := bn n
  have h : B^(n+1)-1 = (1+B*rows n)*(B-1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,rows_mul,Nat.mul_sub,Nat.mul_one,Nat.pow_succ,
      Nat.mul_comm (B^n)]
    have hle := Nat.le_mul_of_pos_right B hn
    omega
  rw [rows_eq,h,Nat.mul_div_cancel _ (by have := bo; omega)]

theorem lane_rows (hi : i < n) : lane (rows n) i = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rows_succ]
    cases i with
    | zero => rw [lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bo]
    | succ i =>
      rw [lane_succ,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt bo,Nat.zero_add]
      exact ih (by omega)

theorem lane_fill (hi : i < n) (hc : c < B) : lane (fill n c) i = c := by
  have hh : ∀ j < n, lane (rows n) j*c < B := by
    intro j hj
    rwa [lane_rows hj,Nat.one_mul]
  rw [fill,lane_mul hi hh,lane_rows hi,Nat.one_mul]

def clip (n x : Nat) := x &&& ((1 <<< (width*n))-1)
def down (n r x : Nat) := (x >>> r) &&& fill n (2^(width-r)-1)
def slide (j c x : Nat) := (x <<< (width*j)) + fill j c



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

def guard := 2^87
def Small (n x : Nat) := ∀ i < n, lane x i < guard
def flags (n x y : Nat) := down n 87 (fill n guard + x - clip n y)
def below (n x y : Nat) : Bool := flags n y x == rows n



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

theorem below_spec (hx : Small n x) (hy : Small n y) (h : below n x y = true)
    (hi : i < n) : lane x i ≤ lane y i := by
  have he := (beq_iff_eq.mp h : flags n y x = rows n)
  have hh := lane_flags hy hx hi
  rw [he,lane_rows hi] at hh
  split at hh <;> omega

end SignedReflection.Reciprocal.Micro.Cmp
