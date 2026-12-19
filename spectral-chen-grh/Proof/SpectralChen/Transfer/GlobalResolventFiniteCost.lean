import SpectralChen.Transfer.GlobalResolventFiniteSpectrum
import SpectralChen.Transfer.GlobalResolventTrace
import SpectralChen.Samples.GlobalSpacingPrice
import SpectralChen.Reflection.GlobalOrderedBound
import SpectralChen.Reflection.GlobalOrderedFiniteSpacing
import SpectralChen.Reflection.GlobalOrderedFinite

/-! The finite analogue of the square-root spacing price.
A cell group may use its own maximum height H, minimum gap G,
and upper bound S on the short-prime moment. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

def moment (H : ℝ) := Moment.price (0.60 + 0.5*(H/2)) 0.5

def kernel (c : Cell) (N : ℕ) (H S : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment H * (√S + √(2*exp (c.b-2*c.Y)/d))

def debit (H S G m y : ℝ) :=
  1.00001 * (1.5 * H / m * moment H) * (√S*exp (-y) + √2 * exp (-(G+y)/2))

variable {c : Cell} {N d : ℕ} {H G S M m t : ℝ}

theorem moment_nonneg (hH : 0 ≤ H) : 0 ≤ moment H := by
  unfold moment Moment.price
  positivity

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) :
    ModulusCost (kernel c N H S) := by
  have h := moment_nonneg hH
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment H := by positivity
  have hr (p d : ℕ) : √(2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(2*exp (c.b-2*c.Y)/d) / √p := by
    have he : 2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (2*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (2*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]

theorem root_saving {y : ℝ} (hn : 0 < N) (hd : 0 < d) (ht : t ≤ log N/2)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    d / √(N:ℝ) ≤ exp (-y) ∧
    d / √(N:ℝ) * √(exp (c.b-2*c.Y)/d) ≤ exp (-(G+y)/2) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hx : 0 < (d:ℝ) := by positivity
  have hr : 0 < √N := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_exp]
    linarith only [ht,hk]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_sqrt (by positivity),log_div (exp_pos _).ne' hx.ne',log_exp,log_exp]
    linarith only [ht,hg,hk]

theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S d / M) ≤ debit H S G m y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hH
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (2:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 2 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (ht : c.T5 d 0.5 0.60) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.L N (Cell.residue N d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hm := c.T8_T9 hn hz hD hY hd hc (by norm_num) (by norm_num) ht
  have hmo : Moment.price (0.60+0.5*log d) 0.5 ≤ moment H := by
    have he : 0.60+0.5*log d ≤ 0.60+0.5*(H/2) := by linarith
    have hh := pow_le_pow_left₀ (by linarith only [log_natCast_nonneg d]) he 2
    unfold moment Moment.price
    linarith
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.60+0.5*log d) 0.5 * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.60+0.5*log d) 0.5 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.kernel_payment
