import SpectralChen.Reflection.GlobalOrderedArchSum
import Chen.GRH.TrueProgression
import Chen.GRH.TrueMicro
import SpectralChen.Samples.GlobalLocalSample
/-! A parity-sensitive Poisson estimate for all primitive characters other
than conductor one, keeping the Euler terms at the small integers. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds
open PoissonMassBound PrimitiveQuadraticBound SignedReflection.Targets
open scoped Classical
variable {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}

theorem gamma_243 :
    ((Complex.digamma ((243:ℂ)/200)).re-log π)/2 ≤ -0.680 := by
  have h := (digamma_bounds (by norm_num : (0:ℝ)<243/200)).2
  have he := gamma_even
  unfold archBound at he
  rw [show (2.43:ℝ)/6.28=(243/200)/3.14 by norm_num,log_div (by norm_num) (by norm_num)] at he
  push_cast at h
  linarith only [h,he,log_le_log (by norm_num : (0:ℝ)<3.14) (by linarith [pi_gt_d20] : 3.14 ≤ π)]

def fee (χ : DirichletCharacter ℂ f) : ℝ :=
  -0.5635-0.1165*(χ (-1)).re + 0.325 - saving χ

theorem fee_le (χ : DirichletCharacter ℂ f) : fee χ ≤ 0 := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm (χ (-1))).trans (χ.norm_le_one _))).1
  unfold fee
  linarith only [h,saving_nonneg χ]

theorem fee_lower (χ : DirichletCharacter ℂ f) : -1.005 ≤ fee χ := by
  have h := (Complex.re_le_norm (χ (-1))).trans (χ.norm_le_one _)
  unfold fee
  linarith only [h,saving_le χ]

theorem marked_mass (g : GRH) (hf : f ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ (193/100) ≤ log f / 2 + fee χ := by
  have h := poisson_identity hf hp g.complete (σ := 243/100) (by norm_num)
  rw [show (243/100:ℝ)-1/2 = 193/100 by norm_num] at h
  push_cast at h
  rw [eulerprice_logDeriv_completed χ (by norm_num [Complex.div_re]), Complex.add_re] at h
  have hf' := congrArg Complex.re (GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ := χ)
    (z := (243/100:ℂ)) (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num [Complex.div_re])))
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hf'
  unfold fee
  rcases χ.even_or_odd with he|ho
  · rw [ite_eq_left he,add_zero,show ((243:ℂ)/100)/2=243/200 by norm_num] at hf'
    rw [show χ (-1)=1 from he,Complex.one_re]
    linarith only [h,hf',gamma_243,logderiv χ]
  rw [ite_eq_right ho.not_even,show ((243:ℂ)/100+1)/2=343/200 by norm_num] at hf'
  rw [show χ (-1)= -1 from ho,Complex.neg_re,Complex.one_re]
  linarith only [h,hf',digamma_gammaFee_odd,logderiv χ]

end SpectralChen.Intervals.Rows.Quadratic.Mark
