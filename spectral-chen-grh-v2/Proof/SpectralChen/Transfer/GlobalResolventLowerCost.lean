import SpectralChen.Transfer.GlobalResolventFiniteCost
import SpectralChen.Transfer.GlobalResolventMiddleTarget

/-! T8 price at the actual height of the remaining modulus. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

def moment (u : ℝ) := Moment.price (0.961 + 0.492*(u/2)) 0.492

def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment u * (√S + √(0.22*exp (c.b-2*c.Y)/d))

def debit (H S G m u y : ℝ) :=
  1.00001 * (1.5 * H / m * moment u) * (√S*exp (-y) + √0.22 * exp (-(G+y)/2))

variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}

theorem moment_nonneg (hu : 0 ≤ u) : 0 ≤ moment u := by
  unfold moment Moment.price
  positivity

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := moment_nonneg hu
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment u := by positivity
  have hr (p d : ℕ) : √(0.22*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(0.22*exp (c.b-2*c.Y)/d) / √p := by
    have he : 0.22*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (0.22*exp (c.b-2*c.Y)/d)/p := by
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
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (0.22*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]

theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hu
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (0.22:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 0.22 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.22)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 {R : ℕ} (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.492) (ht : c.T5 d J 0.961) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 0.22*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue R d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hm := c.T8_T9_target hn hz hD hY hd hc hj (by norm_num) ht
  have hmo : Moment.price (0.961+J*log d) J ≤ moment u := by
    have he := add_le_add (le_refl (0.961:ℝ)) (mul_le_mul hJ hd' (log_natCast_nonneg d) (by norm_num))
    have := log_natCast_nonneg d
    have hh := pow_le_pow_left₀ (by positivity) he 2
    have hc' := mul_le_mul he hJ hj (by positivity)
    have hJ' := pow_le_pow_left₀ hj hJ 2
    unfold moment Moment.price
    linarith only [hh,hc',hJ']
  have hcost : c.cost N d ≤ √S + √(0.22*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(0.22*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.961+J*log d) J * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.961+J*log d) J := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hu
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)

end SpectralChen.Resolvent.Finite.Lower
#print axioms SpectralChen.Resolvent.Finite.Lower.kernel_payment
