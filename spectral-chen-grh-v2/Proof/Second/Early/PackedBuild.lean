import Second.Early.Packed

/-! Generate a lane table by balanced doubling. Only the final integer
is used in the following bit-parallel clock. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes

def buildPow (f : ℕ → ℕ) (offset : ℕ) : ℕ → ℕ
  | 0 => f offset
  | h+1 => buildPow f offset h +
      (buildPow f (offset+2^h) h <<< (width*2^h))

def build (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  clip n (buildPow f 0 (n.log2+1))

theorem buildPow_lt (f : ℕ → ℕ) (hf : ∀ i,f i<B) (offset h : ℕ) :
    buildPow f offset h < B^(2^h) := by
  induction h generalizing offset with
  | zero => simpa [buildPow] using hf offset
  | succ h ih =>
    rw [buildPow,Nat.shiftLeft_eq,Nat.pow_mul,← show B=2^width from rfl,
      Nat.pow_succ,Nat.mul_comm (2^h) 2,two_mul,Nat.pow_add]
    have hl := ih offset
    have hr := ih (offset+2^h)
    have hp := bn (2^h)
    have hr' : buildPow f (offset+2^h) h*B^(2^h) + B^(2^h) ≤ B^(2^h)*B^(2^h) := by
      have hh := Nat.mul_le_mul_right (B^(2^h)) hr
      rw [Nat.succ_mul] at hh
      exact hh
    omega

theorem buildPow_read (f : ℕ → ℕ) (hf : ∀ i,f i<B) (offset h i : ℕ) (hi : i<2^h) :
    lane (buildPow f offset h) i = f (offset+i) := by
  induction h generalizing offset i with
  | zero =>
    have : i=0 := by simpa using hi
    subst i
    simp [buildPow,lane_zero,Nat.mod_eq_of_lt (hf offset)]
  | succ h ih =>
    have hleft := buildPow_lt f hf offset h
    rw [buildPow,Nat.shiftLeft_eq,Nat.pow_mul,← show B=2^width from rfl,Nat.mul_comm]
    have he : buildPow f offset h + B^(2^h)*buildPow f (offset+2^h) h =
        clip (2^h) (buildPow f offset h) +
          (B^(2^h)*buildPow f (offset+2^h) h - clip (2^h) (B^(2^h)*buildPow f (offset+2^h) h)) := by
      rw [clip_eq,clip_eq,Nat.mod_eq_of_lt hleft,Nat.mul_mod_right, Nat.sub_zero]
    rw [he,lane_merge]
    by_cases hle : 2^h ≤ i
    · rw [ite_eq_left hle]
      have h' : i-2^h < 2^h := by
        rw [Nat.pow_succ] at hi
        omega
      rw [lane,show B^i=B^(2^h)*B^(i-2^h) by rw [← Nat.pow_add,Nat.add_sub_of_le hle],
        ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (bn _)]
      change lane (buildPow f (offset+2^h) h) (i-2^h) = _
      rw [ih _ _ h']
      congr 1
      omega
    · rw [ite_eq_right hle,ih _ _ (by omega)]

theorem build_read {n i : ℕ} (f : ℕ → ℕ) (hf : ∀ j,f j<B) (hi : i<n) :
    lane (build n f) i = f i := by
  unfold build
  rw [lane_clip hi,buildPow_read f hf]
  · simp
  · exact hi.trans_le (Nat.le_of_lt ((Nat.lt_log2_self (n:=n))))

end Second.Early

