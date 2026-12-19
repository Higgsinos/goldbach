import SpectralChen.Reflection.GlobalOrderedArchEuler
/-! The real logarithmic derivative with a nonnegative finite deduction. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset EulerFactorBounds SmoothingLimit
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {f : ℕ}

theorem sum_coeff : Summable coeff := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hs : LSeriesSummable (smoothlimit_gm_coefficient χ) (((243/100:ℝ)):ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  refine hs.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn,coeff]
  rw [ite_eq_right hn,smoothlimit_gm_coefficient,norm_mul,
    show (n:ZMod 1) = 1 from Subsingleton.elim _ _,map_one,norm_one,one_mul,
    Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.ofReal_re]
  rfl

theorem small_upper : (∑ n ∈ small, coeff n) ≤ 0.325 :=
  (sum_coeff.sum_le_tsum small (fun i _ => coeff_pos i)).trans
    (eulersharp_vonMangoldt_tsum_le.trans (by norm_num))

def saving (χ : DirichletCharacter ℂ f) := ∑ n ∈ small, coeff n * (1+(χ n).re)

theorem saving_le (χ : DirichletCharacter ℂ f) : saving χ ≤ 0.65 := by
  have h (n : ℕ) (_ : n ∈ small) : coeff n * (1+(χ n).re) ≤ 2*coeff n := by
    have he := (Complex.re_le_norm (χ n)).trans (χ.norm_le_one _)
    linarith only [mul_le_mul_of_nonneg_left he (coeff_pos n)]
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  unfold saving
  linarith only [hh,small_upper]

theorem saving_nonneg (χ : DirichletCharacter ℂ f) : 0 ≤ saving χ := by
  apply sum_nonneg
  intro n _
  refine mul_nonneg (coeff_pos n) ?_
  linarith only [(abs_le.mp ((Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one _))).1]

theorem term_re (χ : DirichletCharacter ℂ f) (n : ℕ) :
    (LSeries.term (smoothlimit_gm_coefficient χ) (((243/100:ℝ)):ℂ) n).re =
      coeff n * (χ n).re := by
  by_cases hn : n = 0
  · simp [hn,coeff]
  have hh : (n:ℂ)^(((243/100:ℝ)):ℂ) = (((n:ℝ)^(243/100:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast]
  rw [LSeries.term_def,ite_eq_right hn,hh,smoothlimit_gm_coefficient,
    div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  unfold coeff
  ring

theorem logderiv [NeZero f] (χ : DirichletCharacter ℂ f) :
    (logDeriv χ.LFunction (243/100:ℂ)).re ≤ 0.325 - saving χ := by
  let z : ℂ := ((243/100:ℝ):ℂ)
  have hz : 1 < z.re := by unfold z;norm_num
  have hs : LSeriesSummable (smoothlimit_gm_coefficient χ) z :=
    χ.LSeriesSummable_twist_vonMangoldt hz
  have he : LSeries (smoothlimit_gm_coefficient χ) z = -logDeriv χ.LFunction z := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hz
  have h := (Complex.hasSum_re hs.hasSum)
  change HasSum _ (LSeries (smoothlimit_gm_coefficient χ) z).re at h
  rw [he,Complex.neg_re] at h
  unfold z at h
  simp only [term_re] at h
  have hn (n : ℕ) : 0 ≤ coeff n + coeff n*(χ n).re := by
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp ((Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one _))).1 (coeff_pos n)]
  have h₀ := sum_coeff.hasSum.add h
  have h₁ := h₀.summable.sum_le_tsum small (fun i _ => hn i)
  rw [h₀.tsum_eq] at h₁
  simp only [← mul_one_add] at h₁
  change saving χ ≤ _ at h₁
  push_cast at h₁
  have hu : ∑' n, coeff n ≤ 0.325 := eulersharp_vonMangoldt_tsum_le.trans (by norm_num)
  linarith only [h₁,hu]

end SpectralChen.Intervals.Rows.Quadratic.Mark
