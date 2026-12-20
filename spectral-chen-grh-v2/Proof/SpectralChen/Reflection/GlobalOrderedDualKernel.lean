import SpectralChen.Reflection.GlobalOrderedPoisson

/-! Pointwise majorization by the Poisson kernels at widths 3/2 and 128. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real SmoothingLimit

theorem kernel_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.594)
    (h₁ : r*w ≤ 0.056) (h₂ : r^2*w ≤ 7.16) :
    w ≤ 0.9*((3/2)/((3/2)^2+r^2)) + 0.1*(128/(128^2+r^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc (0.1:ℝ)]
  have hs : 0 < (3/2)^2+r^2 := by positivity
  have hl : 0 < 128^2+r^2 := by positivity
  by_cases h : r ≤ 20
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)
    rcases le_total r 0.1 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,
        pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he), he]
  have h₃ : 1.33 ≤ r^2*(0.9*(3/2)/((3/2)^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  rcases le_total r 128 with he|he
  · refine (show r^2*w ≤ 0.056*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((show 0.056*r ≤ 1.33 + r^2*(0.1*128/(128^2+r^2)) from ?_).trans
        (add_le_add_left h₃ _))
    rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hl]
    nlinarith only [hr,mul_nonneg (show 0 ≤ 14.13-0.056*(r+88) by linarith)
      (sq_nonneg (r-44))]
  refine h₂.trans ((show (7.16:ℝ) ≤ 1.33+6.4 by norm_num).trans
    (add_le_add h₃ ?_))
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith

theorem window_domination {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.9*K (3/2) τ ρ + 0.1*K 128 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.594 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.81^7/2^6)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.056 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 7.16 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using kernel_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)

end SpectralChen.Intervals.Rows.Ordered.Shift
