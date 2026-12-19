import SpectralChen.Reflection.GlobalOrderedLowerCharge
/-! Exact integer upper envelopes of the T9 short spacing factor. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Real Finset
open SpectralChen.Lanes (shift shift_le)
set_option maxHeartbeats 1200000

def R : ℕ := 1000000000
def top (k : ℕ) := Grid.up (R*984496438^k) (R^k)
def bot (k : ℕ) := R*984496437^(k+1) / R^(k+1)
def weight (k : ℕ) :=
  if 2*top k ≤ R then 2*top k*(R-top k)
  else if R ≤ 2*bot k then 2*bot k*(R-bot k)
  else R^2/2

lemma Rpos : (0:ℝ) < R := by norm_num [R]

lemma step : 984496437/(R:ℝ) ≤ exp (-1/64) ∧ exp (-1/64) ≤ 984496438/(R:ℝ) := by
  have h := abs_le.mp (exp_bound (by norm_num : |(-1:ℝ)/64| ≤ 1) (by decide : 0 < 8))
  norm_num [sum_range_succ,Nat.factorial] at h
  unfold R
  push_cast
  constructor <;> linarith only [h.1,h.2]

lemma top_bound (k : ℕ) : (R:ℝ)*exp (-(k:ℝ)/64) ≤ top k := by
  have he := Rpos
  rw [show -(k:ℝ)/64 = (k:ℝ)*(-1/64) by ring,exp_nat_mul]
  have h := Grid.up_le (R*984496438^k) (R^k) (by unfold R; positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat, mul_div_assoc,← div_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le step.2 k) he.le) h

lemma bot_bound (k : ℕ) : (bot k:ℝ) ≤ (R:ℝ)*exp (-(↑(k+1:ℕ):ℝ)/64) := by
  have he := Rpos
  rw [show -(↑(k+1:ℕ):ℝ)/64 = (↑(k+1:ℕ):ℝ)*(-1/64) by ring,exp_nat_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    step.1 (k+1)) he.le)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (R*984496437^(k+1)) (R^(k+1))

lemma weight_bound (k : ℕ) {x : ℝ} (hl : (bot k:ℝ) ≤ x)
    (hu : x ≤ top k) (hx : x ≤ R) : 2*x*(R-x) ≤ weight k := by
  rw [weight]
  split
  · rename_i h
    have h' : 2*(top k:ℝ) ≤ R := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (R:ℝ)-x-top k by linarith)]
  split
  · rename_i h
    have h' : (R:ℝ) ≤ 2*(bot k:ℝ) := by exact_mod_cast h
    have he : bot k ≤ R := by exact_mod_cast hl.trans hx
    rw [Nat.cast_mul,Nat.cast_sub he]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ x+(bot k:ℝ)-R by linarith)]
  have he : (↑(R^2/2:ℕ):ℝ) = (R:ℝ)^2/2 := by norm_num [R]
  rw [he]
  nlinarith only [sq_nonneg (2*x-(R:ℝ))]

lemma shape {p j : ℕ} (hp : p.Prime) (hj : shift 32 p ≤ j) :
    2*(√(exp ((j:ℝ)/32)/p)-1)*(R:ℝ)^2 ≤
      exp ((j:ℝ)/32) * (1/(p:ℝ)) * (weight (j-shift 32 p):ℝ) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht : 0 < shift 32 p := by
    rw [← not_le,shift_le (by decide) hp.pos]
    norm_num
    exact_mod_cast hp.one_lt
  let m := shift 32 p
  have h₁ := (shift_le (by decide : 0 < 32) hp.pos).mp (show shift 32 p ≤ m by rfl)
  have h₂ : ¬ shift 32 p ≤ m-1 := by unfold m; omega
  rw [shift_le (by decide) hp.pos,not_le] at h₂
  rw [Nat.cast_sub (by exact ht),Nat.cast_one] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have ha := (le_log_iff_exp_le hpos).mpr h₂.le
  have hb := (log_le_iff_le_exp hpos).mpr h₁
  let x := exp ((log p - (j:ℝ)/32)/2)
  have hr := Rpos
  have htm : m ≤ j := hj
  have hx : x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hb,(Nat.cast_le (α:=ℝ)).mpr htm])
  have hu : (R:ℝ)*x ≤ top (j-m) := by
    apply le_trans _ (top_bound _)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr.le
    rw [Nat.cast_sub htm]
    linarith only [hb]
  have hl : (bot (j-m):ℝ) ≤ (R:ℝ)*x := by
    apply le_trans (bot_bound _) _
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr.le
    rw [Nat.cast_add,Nat.cast_sub htm,Nat.cast_one]
    linarith only [ha]
  have hw := weight_bound _ hl hu (mul_le_of_le_one_right hr.le hx)
  have hx₀ : 0 < x := exp_pos _
  have he : exp ((j:ℝ)/32) / p * x^2 = 1 := by
    unfold x
    rw [← exp_nat_mul,← mul_div_right_comm,← exp_add,show (j:ℝ)/32+
      ↑(2:ℕ)*((log p - (j:ℝ)/32)/2) = log p by push_cast;ring,exp_log hpos,div_self hpos.ne']
  have he' : √(exp ((j:ℝ)/32)/p)*x = 1 := by
    have h := congrArg Real.sqrt he
    rwa [Real.sqrt_mul (by positivity),Real.sqrt_sq hx₀.le,Real.sqrt_one] at h
  apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
  rw [show exp ((j:ℝ)/32)*(1/(p:ℝ)) = exp ((j:ℝ)/32)/p by ring,
    mul_right_comm (exp _ / _),he,one_mul]
  linarith only [hw,congrArg (fun t => t*x*(R:ℝ)^2) he']

end SpectralChen.Intervals.Rows.Ordered.Shell
