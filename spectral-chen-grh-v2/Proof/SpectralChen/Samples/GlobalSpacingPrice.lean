import SpectralChen.Samples.GlobalProductAmplitude
import SpectralChen.Samples.GlobalSevenScale

/-! The short-prime spacing term on a partial product d. The omitted
coordinate multiplies the inverse square-root cost by at most √p.
The missing-coordinate amplitude 1/(p-1) absorbs precisely that factor. -/
noncomputable section
namespace SpectralChen.Resolvent
open Real

def spacingPrice (N d : ℕ) : ℝ :=
  (3*log N / (2*√(N:ℝ))) * (log N)^2 * (1.16 + 2*√(exp (log N/3)/d))

variable {N m p : ℕ} {s L : ℝ}

theorem pay_root (hp : 3 ≤ p) : g p ≤ 1 / √p := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hs : √p ≤ (p:ℝ)-1 := by
    apply sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith only [hh]
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (by linarith : (0:ℝ) < p)) hs

theorem spacing_cost (N : ℕ) : ModulusCost (spacingPrice N) := by
  have hL := log_natCast_nonneg N
  have hb : 0 ≤ 3*log N / (2*√(N:ℝ)) * (log N)^2 := by positivity
  have hr (p d : ℕ) : √(exp (log N/3)/(↑(p*d:ℕ):ℝ)) = √(exp (log N/3)/d) / √p := by
    have he : exp (log N/3)/(↑(p*d:ℕ):ℝ) = (exp (log N/3)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold spacingPrice
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold spacingPrice
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    linarith only [div_le_self (sqrt_nonneg (exp (log N/3)/d)) hp']
  · intro p d hp
    unfold spacingPrice
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (exp (log N/3)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,(g_pos hp).2]

theorem exp_price (hL : 4600 ≤ L) : 1000000 * L^3 ≤ exp (0.01*L) := by
  have he : (1000000:ℝ) ≤ exp 15 := calc
    _ ≤ (2.7:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9]) _
    _ = exp 15 := by rw [← exp_nat_mul]; norm_num
  have h : 100*L ≤ exp (L/300) := by
    have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (L/300-15))
      (by norm_num : (0:ℝ) ≤ 1000000)
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (L/300-15)).le
    rw [← exp_add,add_sub_cancel] at hh
    linarith only [hp,hh,hL]
  have hc := pow_le_pow_left₀ (by linarith only [hL]) h 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ) * (L/300) = 0.01*L by push_cast; ring] at hc
  exact (show 1000000 * L^3 = (100*L)^3 by ring).le.trans hc

theorem spacing_saving (hn : 0 < N) (hm : 0 < m) (hL : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.485*log N - log m) :
    (m:ℝ) / √N ≤ exp (-0.01*log N-2*s) ∧
      (m:ℝ) / √N * √(exp (log N/3)/m) ≤ exp (-0.01*log N-2*s) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hx : 0 < (m:ℝ) := by positivity
  have hr : 0 < √N := by positivity
  constructor
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_exp]
    linarith only [hs,hL,h]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_div hx.ne' hr.ne',
      log_sqrt hN.le,log_sqrt (by positivity),log_div (exp_pos _).ne' hx.ne',log_exp,log_exp]
    linarith only [hL,h,log_natCast_nonneg m]

theorem product_seven_scale (hn : 0 < N) (hm : 0 < m) (hl : 4600 ≤ log N)
    (hs : 1 ≤ s) (h : 3*s ≤ 0.485*log N - log m) :
    ((m:ℝ) / 0.2814) * (128 * 1.001 * spacingPrice N m) / (1.005 * v seven) ≤ base s ∧
    (m:ℝ) * seven.prod ≤ √N := by
  have hN : 0 < log N := by linarith only [hl]
  refine ⟨?_,(prime_seven_scale hn hm hl hs (by linarith only [hl,h])).2⟩
  obtain ⟨ha,hb⟩ := spacing_saving hn hm hl hs h
  have h₁ := mul_le_mul_of_nonneg_right ha (pow_nonneg hN.le 3)
  have h₂ := mul_le_mul_of_nonneg_right hb (pow_nonneg hN.le 3)
  have h₃ := mul_le_mul_of_nonneg_left (exp_price hl) (exp_pos (-0.01*log N-2*s)).le
  rw [← exp_add,show -0.01*log N - 2*s + 0.01*log N = -2*s by ring] at h₃
  rw [v_seven]
  unfold spacingPrice base
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,exp_pos (-2*s)]

#print axioms spacing_cost
#print axioms product_seven_scale
end SpectralChen.Resolvent
