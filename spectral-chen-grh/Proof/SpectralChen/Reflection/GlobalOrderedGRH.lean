import SpectralChen.Reflection.GlobalOrderedSpacing
import SpectralChen.Reflection.GlobalOrderedPrime

/-! Actual arithmetic input for (A3′), normalized by X=N/6.
No assumptions on the short-prime mass, long twists or moments are used. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real SmoothingLimit

variable {N d : ℕ} {L : ℝ}

theorem infinite_T5 (grh : smoothlimit_grh) (hl : 4600 ≤ L) (d : ℕ) :
    (infinite L hl).T5 d 1 30 := by
  have hu : 1500 ≤ (infinite L hl).lo := by simp only [lo,infinite]; linarith
  have hu' : 0 < (infinite L hl).lo := by linarith
  refine (infinite L hl).tail_T5 grh rfl hu ?_ ((le_div_iff₀ hu').mpr ?_)
    ((div_le_iff₀ hu').mpr ?_) d
  all_goals simp only [lo,hi,U,infinite]; linarith

theorem infinite_price (hl : 4600 ≤ L) (hd : log d ≤ L/2) :
    Moment.price (30+1*log d) 1 ≤ (1/10)*L^2 := by
  have h0 := log_natCast_nonneg d
  have h : 30 + log d ≤ 0.51*L := by linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 30+log d) h 2
  unfold Moment.price
  nlinarith only [h,hs,hl,show 4600*L ≤ L^2 by nlinarith]

theorem infinite_joint (N d : ℕ) (hl : 4600 ≤ L) (hd : log d ≤ L/2) :
    (infinite L hl).cost N d * Moment.price (30+1*log d) 1 ≤
      L^2 * (1.16 + 2*√(exp (L/3)/d)) := by
  have hcost : 0 ≤ (infinite L hl).cost N d := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left (infinite_price hl hd) hcost).trans
    ((mul_le_mul_of_nonneg_right (cost_bound N d hl) (by positivity : (0:ℝ) ≤ 1/10*L^2)).trans ?_)
  linarith only [sq_nonneg L,mul_nonneg (sq_nonneg L) (sqrt_nonneg (exp (L/3)/d))]

theorem infinite_error (grh : smoothlimit_grh)
    (hl : 4600 ≤ log N) (hd : d ∣ P (exp (0.19*log N))) (hc : N.Coprime d)
    (hs : (d:ℝ) ≤ √(N:ℝ)) :
    let c := infinite (log N) hl
    |c.L N (residue N d) - c.L N (reference d)| / ((N:ℝ)/6) ≤
      (3*log N / (2*√(N:ℝ))) * (log N)^2 * (1.16 + 2*√(exp (log N/3)/d)) := by
  intro c
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < log N := by linarith
  have hD : 2 ≤ exp (0.19 * log N) := by linarith [add_one_le_exp (0.19*log N)]
  have hY : exp (0.19 * log N) ≤ exp (c.Y-c.h) := exp_le_exp.mpr (by
    change 0.19 * log N ≤ log N / 3 - 1
    linarith)
  have hd' : log d ≤ log N / 2 := by
    have ho := modulus_odd hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by obtain ⟨k,hk⟩ := ho; omega)
    simpa [Real.log_sqrt hN.le] using log_le_log hd0 hs
  have he := c.T8_T9 hn (infinite_z _ hl) hD hY hd hc (by norm_num) (by norm_num)
    (infinite_T5 grh hl d)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)/6)).trans ?_
  trans (3*log N/(2*√(N:ℝ))) * (c.cost N d * Moment.price (30+1*log d) 1)
  · apply le_of_eq
    rw [show c.b = log N from rfl]
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  rw [mul_assoc (3*log N/(2*√(N:ℝ))) ((log N)^2)]
  exact mul_le_mul_of_nonneg_left (infinite_joint N d hl hd') (by positivity)

end SpectralChen.Intervals.Rows.Ordered.Cell
