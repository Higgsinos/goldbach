import Second.Flow.Seminorm
import Second.Rows.Response

namespace Second.Flow

open scoped BigOperators
open Second.Rows (lowF lowV)
noncomputable section

lemma divideShift_easy {h α c q : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hc : |c| ≤ 1) {n : ℕ} (hn : 0 < n)
    (hq : 0 < q) (hq' : q ≤ 1-|c| *α^n) (f : ℕ → ℝ) :
    W.value (divideShift h c n f) ≤ (1/q)*W.value f := by
  have hsmall : |c| *α^n < 1 := by linarith
  calc
    _ ≤ W.value f/(1-|c| *α^n) := divideShift_bound W hh hα hc hn hsmall f
    _ ≤ W.value f/q := div_le_div_of_nonneg_left (W.nonneg f) hq hq'
    _ = _ := by ring

lemma halfShift_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) (f : ℕ → ℝ) :
    W.value (divideShift h (1/2) 1 f) ≤ (200/197)*W.value f := by
  have h := divideShift_easy (c := 1/2) (q := 197/200) W hh hα (by norm_num)
    (n := 1) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),pow_one]; linarith) f
  convert h using 1 <;> ring

lemma fullShift_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) (f : ℕ → ℝ) :
    W.value (divideShift h 1 1 f) ≤ (100/97)*W.value f := by
  have h := divideShift_easy (c := 1) (q := 97/100) W hh hα (by norm_num)
    (n := 1) (by norm_num) (by norm_num) (by simp; linarith) f
  convert h using 1 <;> ring

lemma squareShift_bound {h α c : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) (hc : |c| ≤ 1) (f : ℕ → ℝ) :
    W.value (divideShift h c 2 f) ≤ (1000/999)*W.value f := by
  have hsq : α^2 ≤ (3/100:ℝ)^2 := pow_le_pow_left₀ hα hα' 2
  have hcα : |c| *α^2 ≤ (3/100:ℝ)^2 := (mul_le_of_le_one_left (sq_nonneg α) hc).trans hsq
  have h := divideShift_easy (q := 999/1000) W hh hα hc (n := 2) (by norm_num)
    (by norm_num) (by linarith) f
  convert h using 1 <;> ring

/-- A(s) = 1/(16 s(s-1/2)^2), acting by multiplication. -/
def Aop (h : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1/16:ℝ)*divideShift h (1/2) 1 (divideShift h (1/2) 1 (invPower h 3 f)) k

/-- A(s)/(s-1), acting by multiplication. -/
def Bop (h : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := divideShift h 1 1 (invPower h 1 (Aop h f))

lemma Aop_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) (f : ℕ → ℝ) :
    W.value (Aop h f) ≤ (2/31:ℝ)*α^3*W.value f := by
  unfold Aop
  calc
    _ ≤ |(1/16:ℝ)| *W.value (divideShift h (1/2) 1 (divideShift h (1/2) 1 (invPower h 3 f))) := W.scale_le _ _
    _ ≤ |(1/16:ℝ)| *((200/197)*W.value (divideShift h (1/2) 1 (invPower h 3 f))) :=
      mul_le_mul_of_nonneg_left (halfShift_bound W hh hα hα' _) (abs_nonneg _)
    _ ≤ |(1/16:ℝ)| *((200/197)*((200/197)*W.value (invPower h 3 f))) := by
      gcongr
      exact halfShift_bound W hh hα hα' _
    _ ≤ |(1/16:ℝ)| *((200/197)*((200/197)*(α^3*W.value f))) := by
      gcongr
      exact invPower_bound W hα 3 f
    _ ≤ _ := by
      have h : 0 ≤ α^3*W.value f := mul_nonneg (pow_nonneg hα 3) (W.nonneg f)
      norm_num
      nlinarith only [h]

lemma Bop_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) (f : ℕ → ℝ) :
    W.value (Bop h f) ≤ (α^4/15)*W.value f := by
  unfold Bop
  calc
    _ ≤ (100/97)*W.value (invPower h 1 (Aop h f)) := fullShift_bound W hh hα hα' _
    _ ≤ (100/97)*(α^1*W.value (Aop h f)) := by gcongr; exact invPower_bound W hα 1 _
    _ ≤ (100/97)*(α^1*((2/31:ℝ)*α^3*W.value f)) := by gcongr; exact Aop_bound W hh hα hα' _
    _ ≤ _ := by
      have h : 0 ≤ α^4*W.value f := mul_nonneg (pow_nonneg hα 4) (W.nonneg f)
      nlinarith only [h]

/-- The exact F identity on the positive lattice, in the two finite-difference operators. -/
lemma lowF_operator (h : ℝ) (hh : 64 ≤ h) :
    (fun k : ℕ => lowF (h*(k+1))) = fun k => -Aop h (fun _ => 1) k - Bop h (fun j => lowF (h*(j+1))) k := by
  funext k
  let s := h*((k:ℝ)+1)
  have hs : 64 ≤ s := hh.trans (le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s-1 := by linarith
  have hs2 : 0 < s-1/2 := by linarith
  have hden : 0 < 1+16*s*(s-1)*(s-1/2)^2 := by positivity
  have hshift1 : 0 < 1-(1:ℝ)/s := by rw [sub_pos,one_div_lt (by positivity : 0 < s) (by norm_num : (0:ℝ) < 1)]; linarith
  have hshift2 : 0 < 1-(1/2:ℝ)/s := by apply sub_pos.mpr; rw [div_lt_iff₀ hs0,one_mul]; linarith
  simp only [Aop,Bop,divideShift,invPower,pow_one]
  change lowF s = -((1/16:ℝ)*(1/s^3/(1-(1/2:ℝ)/s)/(1-(1/2:ℝ)/s)))-
      ((1/16:ℝ)*(lowF s/s^3/(1-(1/2:ℝ)/s)/(1-(1/2:ℝ)/s))/s/(1-1/s))
  unfold lowF
  have hpoly : 1-s*4+s^2*4 ≠ 0 := by
    rw [show 1-s*4+s^2*4=(2*s-1)^2 by ring]
    exact pow_ne_zero _ (by linarith)
  field_simp [hs0.ne',hs1.ne',hs2.ne',hden.ne',hshift1.ne',hshift2.ne']
  <;> ring_nf
  <;> field_simp [hpoly]
  <;> ring

theorem lowF_seminorm {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) : W.value (fun k => lowF (h*(k+1))) ≤ α^3/15 := by
  let f : ℕ → ℝ := fun k => lowF (h*(k+1))
  have heq : f = fun k => (-1:ℝ)*Aop h (fun _ => 1) k+(-1:ℝ)*Bop h f k := by
    have h := lowF_operator h hh
    convert h using 1
    funext k
    ring
  have hA : W.value (Aop h (fun _ => 1)) ≤ (2/31:ℝ)*α^3 := by
    exact (Aop_bound W hh hα hα' _).trans (by nlinarith [mul_le_mul_of_nonneg_left W.one_le (by positivity : 0 ≤ (2/31:ℝ)*α^3)])
  have hb : W.value f ≤ (2/31:ℝ)*α^3+(α^4/15)*W.value f := by
    calc
      _ = W.value (fun k => (-1:ℝ)*Aop h (fun _ => 1) k+(-1:ℝ)*Bop h f k) := congrArg W.value heq
      _ ≤ W.value (fun k => (-1:ℝ)*Aop h (fun _ => 1) k)+W.value (fun k => (-1:ℝ)*Bop h f k) := W.add_le _ _
      _ ≤ W.value (Aop h (fun _ => 1))+W.value (Bop h f) := by
        apply add_le_add <;> simpa using W.scale_le (-1) _
      _ ≤ _ := add_le_add hA (Bop_bound W hh hα hα' f)
  have hs : α^4 ≤ (3/100:ℝ)^4 := pow_le_pow_left₀ hα hα' 4
  have hsmall : α^4/15 ≤ 1/31 := by norm_num at hs ⊢; linarith
  have hp := mul_le_mul_of_nonneg_right hsmall (W.nonneg f)
  change W.value f ≤ α^3/15
  linarith only [hb,hp]

/-- The numerator of V after removing the sixth power of the amplitude. -/
def Vnum (h : ℝ) (k : ℕ) : ℝ := invPower h 6 (fun _ => 1) k + (-1/16:ℝ)*invPower h 4 (fun _ => 1) k

def Vop (h : ℝ) (k : ℕ) : ℝ := (1/36:ℝ)*divideShift h (-1) 2
  (divideShift h (-1/4) 2 (divideShift h (-1/9) 2 (Vnum h))) k

lemma lowV_operator (h : ℝ) (hh : 64 ≤ h) : (fun k : ℕ => lowV (h*(k+1))) = Vop h := by
  funext k
  let s := h*((k:ℝ)+1)
  have hs : 0 < s := by
    apply mul_pos (by linarith)
    positivity
  have hs0 : s ≠ 0 := hs.ne'
  simp only [Vop,Vnum,divideShift,invPower]
  change lowV s = (1/36:ℝ)*((1/s^6+(-1/16:ℝ)*(1/s^4))/(1-(-1/9:ℝ)/s^2)/(1-(-1/4:ℝ)/s^2)/(1-(-1:ℝ)/s^2))
  have hden : (1+s^2)*(1+4*s^2)*(1+9*s^2) ≠ 0 := by positivity
  have hpoly : 1+s^2*14+s^4*49+s^6*36 ≠ 0 := by positivity
  unfold lowV
  field_simp [hs0,hden,hpoly]
  <;> ring_nf
  <;> field_simp [hpoly]
  <;> ring

lemma Vnum_bound {h α : ℝ} (W : DifferenceSeminorm h α) (hα : 0 ≤ α) (hα' : α ≤ 3/100) :
    W.value (Vnum h) ≤ (64/1000:ℝ)*α^4 := by
  unfold Vnum
  have h4 := (invPower_bound W hα 4 (fun _ => 1)).trans (mul_le_of_le_one_right (pow_nonneg hα 4) W.one_le)
  have h6 := (invPower_bound W hα 6 (fun _ => 1)).trans (mul_le_of_le_one_right (pow_nonneg hα 6) W.one_le)
  calc
    _ ≤ W.value (invPower h 6 (fun _ => 1)) + W.value (fun k => (-1/16:ℝ)*invPower h 4 (fun _ => 1) k) := W.add_le _ _
    _ ≤ α^6+|( -1/16:ℝ)| *W.value (invPower h 4 (fun _ => 1)) := add_le_add h6 (W.scale_le _ _)
    _ ≤ α^6+|( -1/16:ℝ)| *α^4 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    _ ≤ _ := by
      have hs : α^2 ≤ (3/100:ℝ)^2 := pow_le_pow_left₀ hα hα' 2
      have h := mul_le_mul_of_nonneg_right hs (pow_nonneg hα 4)
      norm_num at h ⊢
      nlinarith only [h,pow_nonneg hα 4]

theorem lowV_seminorm {h α : ℝ} (W : DifferenceSeminorm h α) (hh : 64 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3/100) : W.value (fun k => lowV (h*(k+1))) ≤ α^4/500 := by
  rw [lowV_operator h hh]
  unfold Vop
  calc
    _ ≤ |(1/36:ℝ)| *W.value (divideShift h (-1) 2 (divideShift h (-1/4) 2 (divideShift h (-1/9) 2 (Vnum h)))) := W.scale_le _ _
    _ ≤ |(1/36:ℝ)| *((1000/999)*W.value (divideShift h (-1/4) 2 (divideShift h (-1/9) 2 (Vnum h)))) := by
      gcongr
      exact squareShift_bound W hh hα hα' (by norm_num) _
    _ ≤ |(1/36:ℝ)| *((1000/999)*((1000/999)*W.value (divideShift h (-1/9) 2 (Vnum h)))) := by
      gcongr
      exact squareShift_bound W hh hα hα' (by norm_num) _
    _ ≤ |(1/36:ℝ)| *((1000/999)*((1000/999)*((1000/999)*W.value (Vnum h)))) := by
      gcongr
      exact squareShift_bound W hh hα hα' (by norm_num) _
    _ ≤ |(1/36:ℝ)| *((1000/999)*((1000/999)*((1000/999)*((64/1000:ℝ)*α^4)))) := by
      gcongr
      exact Vnum_bound W hα hα'
    _ ≤ _ := by norm_num; nlinarith only [pow_nonneg hα 4]

end
end Second.Flow

