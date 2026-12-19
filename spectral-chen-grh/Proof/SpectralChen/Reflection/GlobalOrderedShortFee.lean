import SpectralChen.Reflection.GlobalOrderedShortGrid
import Chen.Estimates.Common.Reciprocal

/-! A geometric envelope with all updates rounded upwards. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.ShortGrid
open Real Finset
variable {i a r y z p h : ℕ} {x : ℝ}

theorem T_pos : 0 < (T:ℝ) := by norm_num [T]

theorem step_bound (a u : ℕ) :
    (a:ℝ)*u/100000000 ≤ step a u := by
  rw [div_le_iff₀ (by norm_num),mul_comm (step a u:ℝ)]
  have := Nat.div_add_mod (a*u+99999999) 100000000
  have := Nat.mod_lt (a*u+99999999) (by decide : 0 < 100000000)
  exact_mod_cast (show a*u ≤ 100000000*step a u by unfold step;omega)

theorem up_bound (ha : exp ((i:ℝ)/256)*T ≤ a) :
    exp ((↑(i+1:ℕ):ℝ)/256)*T ≤ step a 100391389 := by
  have he : exp (1/256) ≤ 100391389/100000000 := by
    have h := abs_le.mp (exp_bound (by norm_num : |(1:ℝ)/256| ≤ 1) (by decide : 0 < 4))
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h.2]
  rw [Nat.cast_add,Nat.cast_one,add_div,exp_add,mul_right_comm]
  refine (mul_le_mul ha he (exp_pos _).le (by positivity)).trans ?_
  simpa only [Nat.cast_ofNat,mul_div_assoc] using step_bound a 100391389

theorem down_bound (hr : exp (-(i:ℝ)/128)*T ≤ r) :
    exp (-(↑(i+1:ℕ):ℝ)/128)*T ≤ step r 99221794 := by
  have he : exp (-1/128) ≤ 99221794/100000000 := by
    have h := abs_le.mp (exp_bound (by norm_num : |(-1:ℝ)/128| ≤ 1) (by decide : 0 < 5))
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h.2]
  rw [Nat.cast_add,Nat.cast_one,neg_add,add_div,exp_add,mul_right_comm]
  refine (mul_le_mul hr he (exp_pos _).le (by positivity)).trans ?_
  simpa only [Nat.cast_ofNat,mul_div_assoc] using step_bound r 99221794

def raw (x : ℝ) (p : ℕ) := √(exp x/(p:ℝ))-1
def clipped (x : ℝ) (h p : ℕ) := min (T*raw x p) ((h:ℝ)*log p)

theorem raw_le (hp : 0 < p) (ht : exp (x-i/128) ≤ p) :
    raw x p ≤ exp ((i:ℝ)/256)-1 := by
  unfold raw
  rw [sub_le_sub_iff_right]
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [← exp_nat_mul,← exp_add]
  exact exp_le_exp.mpr (by push_cast; linarith)

theorem fee_bound (hz : 0 < z) (hy : (y:ℝ) ≤ 128*x)
    (ha : exp ((i:ℝ)/256)*T ≤ a) (hp : 0 < p)
    (hl : (z:ℝ) ≤ 128*log p) (ht : exp (x-i/128) ≤ p) :
    T*raw x p ≤ (fee y z i a:ℝ)*log p := by
  let d := max z (y-i)
  have hd : 0 < d := hz.trans_le (le_max_left _ _)
  have h₁ : ((a-T:ℕ):ℝ)*128 ≤ (d:ℝ)*(fee y z i a:ℝ) := by
    have := Nat.div_add_mod ((a-T)*128+(d-1)) d
    have := Nat.mod_lt ((a-T)*128+(d-1)) hd
    exact_mod_cast (show (a-T)*128 ≤ d*fee y z i a by change _ ≤ d*(((a-T)*128+(d-1))/d);omega)
  have h₂ : (a:ℝ)-T ≤ ((a-T:ℕ):ℝ) := by
    rw [sub_le_iff_le_add,←Nat.cast_add]
    exact_mod_cast (show a ≤ a-T+T by omega)
  have h₃ : (d:ℝ) ≤ 128*log p := by
    rw [show d = max z (y-i) by rfl,Nat.cast_max]
    refine max_le hl ?_
    rcases le_total i y with he|he
    · rw [Nat.cast_sub he]
      linarith only [hy,(le_log_iff_exp_le (by positivity : 0<(p:ℝ))).mpr ht]
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) z]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (fee y z i a))
  linarith only [h₁,h₂,h₄,ha,mul_le_mul_of_nonneg_left (raw_le hp ht) T_pos.le]

end SpectralChen.Intervals.Rows.Ordered.ShortGrid
