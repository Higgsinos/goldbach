import Chen.Estimates.Early.ReciprocalMicroPeak
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1600000
variable {x y b : ℝ} {i n m k t : ℕ}

def S : ℕ := 1000000000
def E : ℕ := 10000000000
def factor (a : ℕ) := 12*a*S^3 + 6*a^2*S^2 + 4*a^3*S + 3*a^4
def paid (c a v u w : ℕ) : Prop :=
  v*(12*c*S^4-factor a)*E ≤ w*u*(12*c*S^4)
instance (c a v u w : ℕ) : Decidable (paid c a v u w) := by unfold paid; infer_instance
def windowOK (c a b w : ℕ) : Bool :=
  if 2*S ≤ 3*a then decide (paid c a (a^2*(S-a)) (S^3) w)
  else if 3*b ≤ 2*S then decide (paid c a (b^2*(S-b)) (S^3) w)
  else decide (paid c a 4 27 w)

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem E_pos : 0 < (E:ℝ) := by norm_num [E]
lemma paid_sound {a c v u w : ℕ} (hc : 0 < c) (hu : 0 < u) (h : paid c a v u w) :
    (v:ℝ)/u * (1-Cell.correction ((a:ℝ)/S)/c) ≤ (w:ℝ)/E := by
  have h' : v*(12*(c:ℝ)*S^4-factor a)*E ≤ w*u*(12*(c:ℝ)*S^4) := by
    by_cases hh : factor a ≤ 12*c*S^4
    · have h₁ := (Nat.cast_le (α:=ℝ)).mpr h
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hh] at h₁
      push_cast at h₁
      exact h₁
    have h₁ : 12*(c:ℝ)*S^4-factor a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hh)
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₁)
      (by positivity)).trans (by positivity)
  unfold factor at h'
  push_cast at h'
  have hs := S_pos
  have he := E_pos
  unfold Cell.correction
  field_simp
  linarith only [h']

lemma hump_rat {a : ℕ} (ha : a ≤ S) :
    hump ((a:ℝ)/S) = (↑(a^2*(S-a):ℕ):ℝ)/(↑(S^3:ℕ):ℝ) := by
  have hs := S_pos
  rw [hump,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  field_simp

lemma window_sound {a b c w : ℕ} {d : Cell} (hc : d.b ≤ c)
    (ha : (a:ℝ)/S ≤ x) (hb : x ≤ (b:ℝ)/S) (hx : x ≤ 1) (h : windowOK c a b w = true) :
    x*d.W x ≤ (w:ℝ)/E := by
  have h₀ : 0 < c := by exact_mod_cast d.bpos.trans_le hc
  have hs := S_pos
  have he : 0 ≤ (a:ℝ)/S := by positivity
  unfold windowOK at h
  split at h
  · rename_i h₁
    have h₂ : 2 ≤ 3*((a:ℝ)/S) := by
      rw [←mul_div_assoc,le_div_iff₀ hs];exact_mod_cast h₁
    have hu := core_bound hc he ha hx (fall h₂ ha)
    have h₃ : a ≤ S := by exact_mod_cast (div_le_one hs).mp (ha.trans hx)
    rw [hump_rat h₃] at hu
    exact hu.trans (paid_sound h₀ (pow_pos (by decide : 0 < S) 3) (of_decide_eq_true h))
  split at h
  · rename_i h₁
    have h₂ : 3*((b:ℝ)/S) ≤ 2 := by
      rw [←mul_div_assoc,div_le_iff₀ hs];exact_mod_cast h₁
    have hu := core_bound hc he ha hx (rise (he.trans ha) hb h₂)
    rw [hump_rat (by omega : b ≤ S)] at hu
    exact hu.trans (paid_sound h₀ (pow_pos (by decide : 0 < S) 3) (of_decide_eq_true h))
  apply (core_bound hc he ha hx (top (he.trans ha))).trans
  simpa only [Nat.cast_ofNat] using paid_sound h₀ (by decide : 0<27) (of_decide_eq_true h)

end SignedReflection.Reciprocal.Micro
