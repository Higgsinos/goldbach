import Second.Flow.ClockBlock
import SpectralChen.Clocks.GlobalLaneQuote

/-! Packed affine price arithmetic. Each coefficient has its own lane;
the common selector chooses an entire affine bound. -/
set_option maxRecDepth 32768
namespace Second.Early
open Second.Flow
open SpectralChen.Lanes

structure Pack where
  c₀ : ℕ
  c₁ : ℕ

namespace Pack

def read (p : Pack) (i : ℕ) : AffineNat := ⟨lane p.c₀ i,lane p.c₁ i⟩
def fit (n : ℕ) (p : Pack) : Prop := Fits n p.c₀ ∧ Fits n p.c₁
def wide (n : ℕ) (p : Pack) : Prop :=
  ∀ i < n,(p.read i).c0 < 8*lim ∧ (p.read i).c1 < 8*lim
def ok (n : ℕ) (p : Pack) : Bool := SpectralChen.Lanes.ok n p.c₀ && SpectralChen.Lanes.ok n p.c₁
def total (p : Pack) : ℕ := p.c₀+p.c₁

def const (n : ℕ) (a : AffineNat) : Pack := ⟨fill n a.c0,fill n a.c1⟩
def slide (j : ℕ) (a : AffineNat) (p : Pack) : Pack :=
  ⟨SpectralChen.Lanes.slide j a.c0 p.c₀,SpectralChen.Lanes.slide j a.c1 p.c₁⟩
def splice (j : ℕ) (p q : Pack) : Pack :=
  ⟨clip j p.c₀ + (q.c₀-clip j q.c₀),clip j p.c₁ + (q.c₁-clip j q.c₁)⟩

def move (n m b : ℕ) (p q : Pack) : Pack :=
  ⟨rise n m p.c₀ q.c₀,rise n m p.c₁ (scale n q.c₁ b)⟩

def choose (n : ℕ) (p q : Pack) : Pack :=
  let gate := mask n p.total q.total
  ⟨SpectralChen.Lanes.choose n gate q.c₀ p.c₀,SpectralChen.Lanes.choose n gate q.c₁ p.c₁⟩

theorem fit_of_ok {n : ℕ} {p : Pack} (h : p.ok n = true) : p.fit n := by
  simp only [ok,Bool.and_eq_true] at h
  exact ⟨ok_spec h.1,ok_spec h.2⟩

theorem fit_wide {n : ℕ} {p : Pack} (h : p.fit n) : p.wide n :=
  fun i hi => ⟨SpectralChen.Lanes.fits_wide h.1 i hi,SpectralChen.Lanes.fits_wide h.2 i hi⟩

theorem const_read {n i : ℕ} {a : AffineNat} (h : i<n)
    (h0 : a.c0 < B) (h1 : a.c1 < B) : (const n a).read i = a := by
  cases a
  simp [const,read,lane_fill h h0,lane_fill h h1]

theorem const_fit {n : ℕ} {a : AffineNat} (h0 : a.c0 < lim) (h1 : a.c1 < lim) :
    (const n a).fit n := ⟨fits_fill n h0,fits_fill n h1⟩

theorem slide_read {j i : ℕ} {a : AffineNat} (p : Pack)
    (h0 : a.c0 < B) (h1 : a.c1 < B) :
    (p.slide j a).read i = if i<j then a else p.read (i-j) := by
  unfold slide read
  rw [lane_slide h0,lane_slide h1]
  by_cases h : j ≤ i
  · simp [h,not_lt.mpr h]
  · have hi : i<j := Nat.lt_of_not_ge h
    simp [h,hi]

theorem slide_fit {n j : ℕ} {a : AffineNat} {p : Pack}
    (hp : p.fit n) (h0 : a.c0 < lim) (h1 : a.c1 < lim) :
    (p.slide j a).fit n := ⟨hp.1.slide j h0,hp.2.slide j h1⟩

theorem splice_read (j i : ℕ) (p q : Pack) :
    (splice j p q).read i = if j ≤ i then q.read i else p.read i := by
  unfold splice read
  rw [lane_merge,lane_merge]
  split <;> rfl

theorem total_read {n : ℕ} {p : Pack} (hp : p.wide n) {i : ℕ} (hi : i<n) :
    lane p.total i = (p.read i).total := by
  unfold total AffineNat.total
  exact lane_add hi fun j hj => Nat.lt_trans (Nat.add_lt_add (hp j hj).1 (hp j hj).2) (by decide)

theorem total_small {n : ℕ} {p : Pack} (hp : p.wide n) : Small n p.total := by
  intro i hi
  rw [total_read hp hi]
  unfold AffineNat.total
  exact Nat.lt_trans (Nat.add_lt_add (hp i hi).1 (hp i hi).2) (by decide)

theorem choose_read {n : ℕ} {p q : Pack} (hp : p.wide n) (hq : q.wide n) {i : ℕ} (hi : i<n) :
    (choose n p q).read i = if (q.read i).total ≤ (p.read i).total then q.read i else p.read i := by
  let m := mask n p.total q.total
  have hm : ∀ j<n,lane m j = B-1 ∨ lane m j = 0 := by
    intro j hj
    unfold m
    rw [lane_mask (total_small hp) (total_small hq) hj]
    split <;> simp
  unfold choose read
  change AffineNat.mk (lane (SpectralChen.Lanes.choose n m q.c₀ p.c₀) i) (lane (SpectralChen.Lanes.choose n m q.c₁ p.c₁) i) = _
  rw [lane_choose (mask_lt ..) hm _ _ hi,lane_choose (mask_lt ..) hm _ _ hi]
  have he : lane m i = if (q.read i).total ≤ (p.read i).total then B-1 else 0 := by
    unfold m
    rw [lane_mask (total_small hp) (total_small hq) hi,total_read hp hi,total_read hq hi]
  rw [he]
  by_cases h : (q.read i).total ≤ (p.read i).total
  · simp only [ite_eq_left h,ite_true]
    change q.read i = if (q.read i).total ≤ (p.read i).total then q.read i else p.read i
    rw [ite_eq_left h]
  · simp only [ite_eq_right h,ite_eq_right (show 0 ≠ B-1 by decide)]
    change p.read i = if (q.read i).total ≤ (p.read i).total then q.read i else p.read i
    rw [ite_eq_right h]

/-- Moving a lane with a coefficient at most two includes the first
prime coordinate, for which the rounded transfer is slightly above one. -/
theorem up_le_twice {a : ℕ} (ha : a ≤ 2*S) (x : ℕ) : up x a ≤ 2*x := by
  have hp := spos
  apply Nat.le_of_lt_succ
  rw [up,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  have h := Nat.mul_le_mul_left x ha
  rw [← Nat.mul_assoc,Nat.mul_comm x 2] at h
  omega

theorem rise_read {n m x y : ℕ}
    (hx : ∀ i<n,lane x i < lim) (hy : ∀ i<n,lane y i < lim)
    (hm : m ≤ 2*S) {i : ℕ} (hi : i<n) :
    lane (rise n m x y) i = inc m (lane x i) (lane y i) := by
  have h1 : ∀ j<n,lane x j+lane y j < B := by
    intro j hj
    exact Nat.lt_trans (Nat.add_lt_add (hx j hj) (hy j hj)) (by decide)
  have h2 : ∀ j<n,lane (x+y) j*m+(S-1) < B := by
    intro j hj
    rw [lane_add hj h1]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.le_of_lt (Nat.add_lt_add (hx j hj) (hy j hj))) hm) _) (by decide)
  have h3 : ∀ j<n,lane x j + lane (scale n (x+y) m) j < B := by
    intro j hj
    rw [lane_scale hj h2,lane_add hj h1]
    have h := up_le_twice hm (lane x j+lane y j)
    have hx' := hx j hj
    have hy' := hy j hj
    have hB : 5*lim < B := by decide
    omega
  rw [rise,lane_add hi h3,lane_scale hi h2,lane_add hi h1,inc]

theorem scale_read_fit {n x b : ℕ} (hx : Fits n x) (hb : b ≤ S) :
    Fits n (scale n x b) ∧ ∀ i<n,lane (scale n x b) i = up (lane x i) b := by
  have h : ∀ j<n,lane x j*b+(S-1) < B := by
    intro j hj
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_of_lt (hx j hj)) hb) _) (by decide)
  refine ⟨?_,fun i hi => lane_scale hi h⟩
  intro i hi
  rw [lane_scale hi h]
  exact (up_le hb _).trans_lt (hx i hi)

def roundedMove (p q : AffineNat) (m b : ℕ) : AffineNat :=
  ⟨inc m p.c0 q.c0,inc m p.c1 (up q.c1 b)⟩

theorem move_read {n m b : ℕ} {p q : Pack} (hp : p.fit n) (hq : q.fit n)
    (hm : m ≤ 2*S) (hb : b ≤ S) {i : ℕ} (hi : i<n) :
    (move n m b p q).read i = roundedMove (p.read i) (q.read i) m b := by
  obtain ⟨hh,he⟩ := scale_read_fit hq.2 hb
  unfold move read roundedMove
  rw [rise_read hp.1 hq.1 hm hi,rise_read hp.2 hh hm hi,he i hi]

theorem move_wide {n m b : ℕ} {p q : Pack} (hp : p.fit n) (hq : q.fit n)
    (hm : m ≤ 2*S) (hb : b ≤ S) : (move n m b p q).wide n := by
  intro i hi
  rw [move_read hp hq hm hb hi]
  have hp0 := hp.1 i hi
  have hp1 := hp.2 i hi
  have hq0 := hq.1 i hi
  have hq1 := hq.2 i hi
  have hqb := up_le hb (lane q.c₁ i)
  have h0 := up_le_twice hm (lane p.c₀ i+lane q.c₀ i)
  have h1 := up_le_twice hm (lane p.c₁ i+up (lane q.c₁ i) b)
  simp only [roundedMove,read,inc]
  omega

theorem ceil_le {x n d : ℕ} (hd : 0<d) (h : x ≤ n*d) : ceilNat x d ≤ n := by
  apply Nat.le_of_lt_succ
  rw [ceilNat,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

theorem up_eq_ceil (x a : ℕ) : up x a = ceilNat (x*a) priceScale := by
  unfold up ceilNat
  have he : priceScale = S := rfl
  rw [he,Nat.add_sub_assoc (Nat.one_le_of_lt spos)]

theorem roundedMove_major (p q : AffineNat) (m b : ℕ) :
    (p.move q m b).c0 ≤ (roundedMove p q m b).c0 ∧
    (p.move q m b).c1 ≤ (roundedMove p q m b).c1 := by
  have hq := le_ceilNat_mul (q.c1*b) priceScale priceScale_pos
  have hh : m*(p.c1*priceScale+b*q.c1) ≤
      ceilNat (m*(p.c1+ceilNat (q.c1*b) priceScale)) priceScale*(priceScale*priceScale) := by
    calc
      _ ≤ m*((p.c1+ceilNat (q.c1*b) priceScale)*priceScale) := by
        rw [Nat.add_mul,Nat.mul_comm b q.c1]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hq _)
      _ = (m*(p.c1+ceilNat (q.c1*b) priceScale))*priceScale := by ring
      _ ≤ _ := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (le_ceilNat_mul _ _ priceScale_pos)
  constructor
  · unfold AffineNat.move roundedMove inc
    rw [up_eq_ceil,Nat.mul_comm]
  · simp only [AffineNat.move,roundedMove,inc,up_eq_ceil]
    rw [Nat.mul_comm (p.c1+ceilNat (q.c1*b) priceScale) m]
    exact Nat.add_le_add_left (ceil_le (Nat.mul_pos priceScale_pos priceScale_pos) hh) _

noncomputable section
theorem roundedMove_eval (p q : AffineNat) (m b : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (p.move q m b).eval β ≤ (roundedMove p q m b).eval β := by
  obtain ⟨h0,h1⟩ := roundedMove_major p q m b
  unfold AffineNat.eval
  exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast h0) priceScale_real_pos.le)
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast h1) priceScale_real_pos.le) hβ)
end

end Pack
end Second.Early




