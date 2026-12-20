import Std

/-! Fixed-width arithmetic for the signed interval computation.
A lane is one digit in base 2^160. All arithmetic statements below are
about natural numbers, including the behaviour at the two edges. -/
namespace SpectralChen.Lanes

def width := 160
def B := 2^width
def lane (x i : Nat) : Nat := x / B^i % B
def rows (n : Nat) : Nat := ((1 <<< (width*n))-1)/(B-1)
def fill (n c : Nat) := rows n * c

theorem bp : 0 < B := Nat.two_pow_pos _
theorem bo : 1 < B := by decide
theorem bn (i : Nat) : 0 < B^i := Nat.pow_pos bp

variable {x y i j k n a b c : Nat}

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

end SpectralChen.Lanes
