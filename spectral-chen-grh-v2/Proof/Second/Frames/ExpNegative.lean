import SpectralChen.Transfer.GlobalResolventExpTable

/-! A directed lower exponential at a negative rational argument. The
integer initial subtraction and every squaring are rounded downward. -/
open Real
namespace Second.Frames
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
open SpectralChen.Resolvent.Finite (prec prec_pos squares squares_le)

def negLower (a b : ℕ) : ℕ := squares 72 (prec-(a*prec/(b*2^72)+1))

theorem negLower_le (a : ℕ) {b : ℕ} (hb : 0<b) :
    (negLower a b:ℝ)≤prec*exp (-(a:ℝ)/b) := by
  let d:=b*2^72
  let x:=a*prec/d+1
  let z:ℝ:=-(a:ℝ)/d
  have hd : 0<d := by dsimp [d]; positivity
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hc : ((a*prec:ℕ):ℝ)/d≤(x:ℝ) := by
    rw [div_le_iff₀ hd']
    have h : a*prec < x*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast h.le
  have hbase : ((prec-x:ℕ):ℝ)≤prec*exp z := by
    by_cases h : x≤prec
    · rw [Nat.cast_sub h]
      have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp z) prec_pos.le
      push_cast at hc
      have he : (prec:ℝ)*(1+z)=prec-(a:ℝ)*prec/d := by unfold z; ring
      rw [add_comm,he] at h0
      linarith only [hc,h0]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),Nat.cast_zero]
      positivity
  have h := squares_le 72 hbase
  change (negLower a b:ℝ)≤prec*exp _ at h
  refine h.trans_eq ?_
  unfold z d
  push_cast
  congr 2
  field_simp [show (b:ℝ)≠0 by exact_mod_cast hb.ne']
  <;> norm_num

theorem exp_lt_integer {a b n : ℕ} (hb : 0<b) (h : prec<n*negLower a b) :
    exp ((a:ℝ)/b)<(n:ℝ) := by
  have h1 : (prec:ℝ)<(n:ℝ)*(negLower a b:ℝ) := by exact_mod_cast h
  have h2:=h1.trans_le (mul_le_mul_of_nonneg_left (negLower_le a hb) (Nat.cast_nonneg n))
  have h3 : (1:ℝ)<(n:ℝ)*exp (-(a:ℝ)/b) := by
    have h : (prec:ℝ)*1<(prec:ℝ)*((n:ℝ)*exp (-(a:ℝ)/b)) := by convert h2 using 1 <;> ring
    exact lt_of_mul_lt_mul_left h prec_pos.le
  rw [neg_div,exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h3
  exact h3

end Second.Frames


