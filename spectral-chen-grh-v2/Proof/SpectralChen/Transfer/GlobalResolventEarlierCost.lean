import SpectralChen.Transfer.GlobalResolventMiddleSpectrum

/-! A uniform comparison for S06 and S07. The loss of 1.265
covers both the larger T5 slope and a spacing coefficient of 0.162. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset


variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}

def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) := 1.265 * Middle.kernel c N H S u d

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := Middle.kernel_cost c N S hH hu
  refine ⟨fun d => mul_nonneg (by norm_num) (h.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (h.down p d hp) (by norm_num),?_⟩
  intro p d hp
  rw [kernel,kernel,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hp) (by norm_num)

private theorem cost_comparison {m S a t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hs : 0.741*m ≤ S) (ha : a ≤ 0.162*t) :
    1.088 * √(m + a) ≤ 1.265 * (√S + √(0.12*t)) := by
  have hs' : 0 ≤ S := by linarith
  have h : 1.088 * √(m + a) ≤ 1.088 * √(m + 0.162*t) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add le_rfl ha)) (by norm_num)
  apply h.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,add_sq,sq_sqrt (by positivity),sq_sqrt hs',sq_sqrt (by positivity)]
  linarith only [hm,hs,ht,show 0 ≤ 2*√S*√(0.12*t) by positivity]

private theorem moment_comparison {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.465)
    (hd : log d ≤ u/2) :
    Moment.price (0.962+J*log d) J ≤ 1.088 * Middle.moment u := by
  have hl := log_natCast_nonneg d
  have hu : 0 ≤ u := by linarith
  have ha := add_le_add (le_refl (0.962:ℝ)) (mul_le_mul hJ hd hl (by norm_num))
  have hb := pow_le_pow_left₀ (by positivity) ha 2
  have hc := mul_le_mul ha hJ hj (by positivity)
  have hJ' := pow_le_pow_left₀ hj hJ 2
  unfold Middle.moment Moment.price
  linarith only [hb,hc,hJ',hu,sq_nonneg u]

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 {R : ℕ} (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.465)
    (ht : c.T5 d J 0.962) (hS : 0.741 * Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 0.162*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue R d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ Fourier.mass (c.short N) := by unfold Fourier.mass; positivity
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hm := c.T8_T9_target hn hz hD hY hd hc hj (by norm_num) ht
  have hmo := moment_comparison hj hJ hd'
  have hcost : 1.088 * c.cost N d ≤ 1.265 * (√S + √(0.12*exp (c.b-2*c.Y)/d)) := by
    rw [mul_div_assoc]
    apply cost_comparison hS' (by positivity) hS
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsp (by positivity)
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.962+J*log d) J * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.962+J*log d) J := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := Middle.moment_nonneg hu

  let k := 3*H/(2*√(N:ℝ))
  have hk : 0 ≤ k := by unfold k; positivity
  have h₄ := mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity : 0 ≤ 2*√(N:ℝ))) hmo h₂ hk
  apply (mul_le_mul_of_nonneg_right h₄ h₁).trans
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ k * Middle.moment u)) ?_)
  · exact le_of_eq (by unfold k; ring)
  · exact le_of_eq (by unfold kernel Middle.kernel k; ring)

end SpectralChen.Resolvent.Finite.Earlier
#print axioms SpectralChen.Resolvent.Finite.Earlier.kernel_T9
