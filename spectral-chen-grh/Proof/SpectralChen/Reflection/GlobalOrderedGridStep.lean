import SpectralChen.Reflection.GlobalOrderedGridData
import Chen.Estimates.Common.ReciprocalProduct

/-! Soundness of the integer rounding for the reciprocal-prime clock. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Grid
open Real Finset
variable {n l b d : ℕ}

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem log_update (hn : 18999 ≤ n) (hl : log n ≤ (l:ℝ)/scale) :
    log (↑(n+2:ℕ):ℝ) ≤ (update n l:ℝ)/scale := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+2)/n by positivity)
  rw [log_div (by positivity) hn0.ne',show ((n:ℝ)+2)/n - 1 = 2/n by field_simp;ring] at h
  let r := (2*scale+(n-1))/n
  have hr : 2*scale ≤ n*r := by
    have := Nat.div_add_mod (2*scale+(n-1)) n
    have := Nat.mod_lt (2*scale+(n-1)) (by omega : 0 < n)
    unfold r
    omega
  have hr' : 2/(n:ℝ) ≤ (r:ℝ)/scale := by
    rw [div_le_div_iff₀ hn0 scale_pos,mul_comm (r:ℝ)]
    exact_mod_cast hr
  unfold update
  push_cast
  rw [add_div]
  unfold r at hr'
  linarith only [h,hl,hr']

theorem debit_le (hn : 18999 ≤ n) (hl : log (↑(n+2:ℕ):ℝ) ≤ (l:ℝ)/scale) :
    (debit (n+2) l:ℝ)/scale ≤ log (log (↑(n+2:ℕ):ℝ)) - log (log n) := by
  have hn₁ : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have hn₀ : (0:ℝ)<n := by linarith
  have hx : 0 < (n:ℝ)+2 := by positivity
  have hx' : 0 < log ((n:ℝ)+2) := log_pos (by linarith)
  have hu := log_pos hn₁
  have h := log_le_sub_one_of_pos (div_pos hn₀ hx)
  rw [log_div hn₀.ne' hx.ne',show (n:ℝ)/(n+2)-1 = -2/(n+2) by field_simp; ring] at h
  have h' := log_le_sub_one_of_pos (div_pos hu hx')
  rw [log_div hu.ne' hx'.ne',
    show log (n:ℝ)/log (n+2)-1 = (log n-log (n+2))/log (n+2) by field_simp] at h'
  push_cast at hl ⊢
  let D := (debit (n+2) l:ℝ)
  have hs := scale_pos
  have hd : 0 ≤ D := by unfold D; positivity
  have he : D * (((n:ℝ)+2)*(l:ℝ)) ≤ 2*scale*(scale:ℝ) := by
    unfold D debit
    exact_mod_cast Nat.div_mul_le_self (2*scale*scale) ((n+2)*l)
  have h₀ : D/scale * log (n+2) ≤ 2/(n+2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ D/scale)).trans ?_
    field_simp
    linarith only [he]
  have h₁ := (le_div_iff₀ hx').mp h'
  apply le_of_mul_le_mul_right _ hx'
  change D/scale * _ ≤ _
  rw [neg_div] at h
  linarith only [h,h₀,h₁]

theorem charge_le (hn : 0 < n) (hp : n.Prime)
    (hd : d = 0 ∨ 1 < d ∧ d < n ∧ n%d = 0) :
    1/(n:ℝ) ≤ (charge n d:ℝ)/scale := by
  have e : d = 0 := by
    rcases hd with h|⟨h₁,h₂,h₃⟩
    · exact h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with h | h <;> omega
  have he : scale ≤ n*((scale+(n-1))/n) := by
    have := Nat.div_add_mod (scale+(n-1)) n
    have := Nat.mod_lt (scale+(n-1)) hn
    omega
  rw [charge,ite_eq_left e,div_le_div_iff₀ (by positivity) scale_pos,one_mul,mul_comm]
  exact_mod_cast he

theorem residual (n l b d : ℕ) :
    (b:ℝ)/scale + (charge n d:ℝ)/scale - (debit n l:ℝ)/scale ≤
       (↑(b + charge n d - debit n l:ℕ):ℝ)/scale := by
  rw [← add_div,← sub_div]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  rw [← Nat.cast_add]
  rw [sub_le_iff_le_add,← Nat.cast_add]
  exact_mod_cast (show b + charge n d ≤ b + charge n d - debit n l + debit n l by omega)

end SpectralChen.Intervals.Rows.Ordered.Grid
