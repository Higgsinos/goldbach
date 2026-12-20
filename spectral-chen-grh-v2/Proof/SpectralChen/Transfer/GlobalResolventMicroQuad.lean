import SpectralChen.Transfer.GlobalResolventMicroMap

namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes

structure Fee where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving Inhabited

def Fee.ok (F : Fee) : Bool :=
  decide (F.a < 2^98 ∧ F.b < 2^98 ∧ F.c < 2^98 ∧ F.d < 2^98 ∧ F.e < 2^98 ∧ F.f < 2^98)

def Fee.listing (F : Fee) (n m x y : ℕ) :=
  let u := falling n m x
  let v := falling n m y
  quote n F.a F.b x y + quote n F.c F.d u v +
    quote n F.e F.f (falling n m u) (falling n m v)

noncomputable section
def rem (m k : ℕ) : ℝ := ((m-k:ℕ):ℝ)/2048
def Fee.amount (F : Fee) (m k : ℕ) :=
  let t := rem m k
  ((F.a:ℝ)+F.c*t+F.e*t^2)/(S:ℝ)*exp (-(k:ℝ)/64) +
    ((F.b:ℝ)+F.d*t+F.f*t^2)/(S:ℝ)*exp (-(k:ℝ)/128)

variable {n m x y k a b : ℕ} {F : Fee} {u v : ℝ}

def Bound (n x k : ℕ) (u : ℝ) :=
  (∀ i < n, lane x i ≤ Lanes.E) ∧ u ≤ lane x k / (expUnit:ℝ)

theorem Bound.fall (h : Bound n x k u) (hm : m ≤ 2048) (hk : k < n) :
    Bound n (falling n m x) k (rem m k * u) := by
  refine ⟨fun i hi => (falling_spec hm h.1 hi).2,?_⟩
  rw [(falling_spec hm h.1 hk).1]
  have ht : ((m-k:ℕ):ℝ)*lane x k ≤ ((↑(((m-k)*lane x k+2047)/2048:ℕ)):ℝ)*2048 := by
    exact_mod_cast (show (m-k)*lane x k ≤ ((m-k)*lane x k+2047)/2048*2048 by omega)
  apply le_trans (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ rem m k by unfold rem; positivity))
  have := expUnit_pos
  unfold rem
  field_simp
  linarith only [ht]

theorem quoted (hx : Bound n x k u) (hy : Bound n y k v) (hk : k < n)
    (ha : a < 2^98) (hb : b < 2^98) :
    ((a:ℝ)*u+b*v)/S ≤ lane (quote n a b x y) k / (S:ℝ) := by
  have hs := scale_pos
  rw [lane_quote hk ha hb hx.1 hy.1]
  apply div_le_div_of_nonneg_right _ hs.le
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _))).trans
  apply le_trans _ (rounded_ratio (a*lane x k+b*lane y k))
  push_cast
  exact le_of_eq (by ring)

theorem quoted_max (x y n a b : ℕ) (hk : k < n) : lane (quote n a b x y) k < 2^100 := by
  rw [quote,lane_down hk (by decide),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_of_lt_of_le (lane_lt _ _) (by decide)

theorem listing (h : F.ok = true) (ht : Tables 64 n x y) (hm : m ≤ 2048) (hk : k < n) :
    F.amount m k ≤ lane (F.listing n m x y) k / (S:ℝ) ∧ lane (F.listing n m x y) k < guard := by
  let a := falling n m x
  let b := falling n m y
  let X := quote n F.a F.b x y
  let Y := quote n F.c F.d a b
  let Z := quote n F.e F.f (falling n m a) (falling n m b)
  have h₁ (i) (hi : i < n) : lane X i + lane Y i < B :=
    Nat.lt_trans (Nat.add_lt_add (quoted_max _ _ _ _ _ hi) (quoted_max _ _ _ _ _ hi)) (by decide)
  have h₂ (i) (hi : i < n) : lane (X+Y) i + lane Z i < guard := by
    rw [lane_add hi h₁]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (quoted_max _ _ _ _ _ hi)
      (quoted_max _ _ _ _ _ hi)) (quoted_max _ _ _ _ _ hi)) (by decide)
  change _ ≤ lane (X+Y+Z) k / (S:ℝ) ∧ lane (X+Y+Z) k < guard
  rw [lane_add hk (fun i hi => Nat.lt_trans (h₂ i hi) guard_lt)]
  refine ⟨?_,h₂ k hk⟩
  rw [lane_add hk h₁]
  have hx : Bound n x k (exp (-(k:ℝ)/64)) := by
    obtain ⟨L,r,hK,hf⟩ := ht.main
    have he : L = 32 := by omega
    subst L
    exact ⟨ht.fast_max,by convert hf.half hk using 2; ring⟩
  have hy : Bound n y k (exp (-(k:ℝ)/128)) := by
    obtain ⟨r,hf⟩ := ht.aux
    exact ⟨ht.slow_max,by convert hf.half hk using 2; ring⟩
  have h₃ := hx.fall hm hk
  have h₄ := hy.fall hm hk
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := of_decide_eq_true h
  have hp := add_le_add (add_le_add (quoted hx hy hk ha hb) (quoted h₃ h₄ hk hc hd))
    (quoted (h₃.fall hm hk) (h₄.fall hm hk) hk he hf)
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  apply le_trans _ hp
  unfold Fee.amount
  exact le_of_eq (by ring)

end
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.listing
