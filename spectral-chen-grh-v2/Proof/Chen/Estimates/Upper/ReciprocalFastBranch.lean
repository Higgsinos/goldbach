import Chen.Estimates.Upper.ReciprocalFastSlice
import Chen.Estimates.Upper.ReciprocalFastLog

noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
set_option maxHeartbeats 1700000
variable {l r a c m t u v : ℕ} {d : ℝ}

lemma up_scale {a b : ℕ} (hb : 0 < (b:ℝ)) :
    (a:ℝ)/b/D ≤ (up a b:ℝ)/D :=
  div_le_div_of_nonneg_right (up_bound hb) D_pos.le

lemma scale_K (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (t : ℕ) :
    K ((a:ℝ)/m) (t/((m:ℝ)*u)) ≤
      (m:ℝ)*2*u*p (a*u) (a*u+t) / ((2*(a:ℝ)*u+t)*q (a*u) (a*u+t)) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  obtain ⟨hq,h⟩ := pq_log (Nat.mul_pos ha hu) (Nat.le_add_right (a*u) t)
  have he : 1+(t/((m:ℝ)*u))/((a:ℝ)/m) = ((↑(a*u+t:ℕ)):ℝ)/(a*u:ℕ) := by
    push_cast
    field_simp
  rw [K,ite_eq_left (by positivity),he]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  exact le_of_eq (by field_simp)

lemma kern_bound (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    K ((a:ℝ)/m) (t/(m:ℝ)) ≤ (kern a t m:ℝ)/D := by
  have h := scale_K ha hm (show 0 < 1 by decide) t
  simp only [Nat.cast_one,mul_one] at h
  have hq := (pq_log ha (Nat.le_add_right a t)).1
  have hd := D_pos
  have hb : 0 < ((↑((2*a+t)*q a (a+t):ℕ)):ℝ) := by push_cast; positivity
  apply h.trans
  apply le_trans _ (up_scale hb)
  push_cast
  apply le_of_eq
  field_simp

lemma scaled_branch (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (t : ℕ) :
    (u:ℝ)/v*K ((a:ℝ)/m) (t/((m:ℝ)*u)) ≤
    (up (D*m*2*u*u*p (a*u) (a*u+t)) (v*(2*a*u+t)*q (a*u) (a*u+t)):ℝ)/D := by
  have hq := (pq_log (Nat.mul_pos ha hu) (Nat.le_add_right (a*u) t)).1
  have hd := D_pos
  have hb : 0 < ((↑(v*(2*a*u+t)*q (a*u) (a*u+t):ℕ)):ℝ) := by push_cast; positivity
  apply (mul_le_mul_of_nonneg_left (scale_K ha hm hu t) (by positivity : 0 ≤ (u:ℝ)/v)).trans
  apply le_trans _ (up_scale hb)
  push_cast
  apply le_of_eq
  field_simp

lemma branch_bound (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hl : 0 < l) (hlr : l < r) (hc : r ≤ c) (hA : c ≤ a+l) :
    (∫ t in Set.Ioc ((l:ℝ)/d) (r/d),
      K ((a:ℝ)/m) (c/(m:ℝ)-d/m*t)/t) ≤ (branch l r a c m:ℝ)/D := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hl.trans hlr
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (l:ℝ) < r := by exact_mod_cast hlr
  have h₂ : (r:ℝ) ≤ c := by exact_mod_cast hc
  have h₃ : (c:ℝ) ≤ (a:ℝ)+l := by exact_mod_cast hA
  obtain ⟨hv,h⟩ := pq_log hl hlr.le
  have hu₀ := (log_lower hl' hr').trans h
  have hu := (div_pos (sub_pos.mpr h₁) hr').trans_le hu₀
  have hu' : 0 < (p l r:ℝ) := (div_pos_iff_of_pos_right hv).mp hu
  have hp : 0 < p l r := by exact_mod_cast hu'
  have hq : 0 < q l r := by exact_mod_cast hv
  have hL : log ((r/d)/(l/d)) ≤ (p l r:ℝ)/q l r := by
    rw [div_div_div_cancel_right₀ hd.ne']
    exact h
  have hL' : (p l r:ℝ)/q l r ≤ (r/d-l/d)/(l/d) := by
    rw [←sub_div,div_div_div_cancel_right₀ hd.ne']
    exact pq_upper hl hlr.le
  have ht : (r-l)*q l r ≤ c*p l r := by
    have h₀ := (div_le_div_iff₀ hr' hv).mp hu₀
    have h₄ : ((r:ℝ)-l)*(q l r:ℝ) ≤ (c:ℝ)*p l r := by
      linarith only [h₀,mul_le_mul_of_nonneg_right h₂ hu'.le]
    rw [←Nat.cast_sub hlr.le] at h₄
    exact_mod_cast h₄
  have ha' : 0 < (a:ℝ)/m := by positivity
  have hlr' := (div_lt_div_iff_of_pos_right hd).mpr h₁
  apply (affine_price ha' (div_pos hl' hd) hlr' (by positivity : 0 ≤ d/m)
    (show d/m*(r/d) ≤ (c:ℝ)/m by field_simp; exact h₂)
    (by field_simp; linarith only [h₃]) hL hL').trans
  let t := c*p l r - (r-l)*q l r
  have he : c/(m:ℝ)-d/m*((r/d-l/d)/((p l r:ℝ)/q l r)) = t/((m:ℝ)*p l r) := by
    unfold t
    rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlr.le]
    field_simp
  rw [he]
  exact scaled_branch ha hm hp hq t

end SignedReflection.Reciprocal.Window.Fast
