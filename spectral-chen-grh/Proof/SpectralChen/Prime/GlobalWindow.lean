import SpectralChen.Samples.GlobalRecursion
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The quadratic window. The explicit formula and the real logarithmic
derivative identity on the critical line are analytic inputs. The residues
are summed with multiplicities and the kernel comparison is proved here. -/

noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset ArithmeticFunction
open scoped Classical

def eta : ℝ := 50/193

def kernel (N n : ℕ) : ℝ := ((n:ℝ)/N)*(1-(n:ℝ)/N)

def vonWeight (N n : ℕ) : ℝ := Λ n * kernel N n

def Q {d : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ range N, (vonWeight N n : ℂ) * χ n

def zero (t : ℝ) : ℂ := 1/2 + (t:ℂ) * Complex.I

def poisson (t : ℝ) : ℝ := 1.93 / (1.93^2 + t^2)

def residue (x t : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * Complex.exp (↑(Real.log x * t) * Complex.I) /
    ((zero t + 1)*(zero t + 2))

theorem denominator (t : ℝ) :
    1.93^2 + t^2 ≤ ‖(zero t + 1)*(zero t + 2)‖ := by
  have h1 : ‖zero t + 1‖^2 = t^2+9/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [zero]
    ring
  have h2 : ‖zero t + 2‖^2 = t^2+25/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [zero]
    ring
  have he : (1.93^2+t^2)^2 ≤ ‖(zero t + 1)*(zero t + 2)‖^2 := by
    rw [norm_mul,mul_pow,h1,h2]
    nlinarith only [sq_nonneg t]
  exact le_of_sq_le_sq he (norm_nonneg _)

theorem residue_le (x t : ℝ) :
    ‖residue x t‖ ≤ (Real.sqrt x / 1.93) * poisson t := by
  unfold residue poisson
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : Real.sqrt x / 1.93 * (1.93 / (1.93^2+t^2)) =
      Real.sqrt x / (1.93^2+t^2) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by norm_num : (1.93:ℝ) ≠ 0)]
  rw [he]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (denominator t)

def archBound (s : ℝ) := Real.log (s/6.28)/2 - 1/(2*s)

private theorem log_cmp {x : ℝ} (hx : 0 < x) (n : ℕ) :
    n * Real.log 2 + 8 * Real.log x ≤ 2^n * x^8 - 1 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2^n * x^8)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

theorem gamma_even : archBound 2.43 < -0.680 := by
  have h := log_cmp (by norm_num : (0:ℝ) < 2.43/6.28) 11
  unfold archBound
  norm_num at h ⊢
  linarith only [h, Real.log_two_gt_d9]

theorem gamma_odd : archBound 3.43 < -0.447 := by
  have h := log_cmp (by norm_num : (0:ℝ) < 3.43/6.28) 7
  unfold archBound
  norm_num at h ⊢
  linarith only [h, Real.log_two_gt_d9]

def delta (f : ℕ) : ℝ := if f = 1 then 1 else 0

def centerTerm (N f : ℕ) : ℂ := ((delta f * ((N:ℝ)/6) : ℝ) : ℂ)

def residual (N f : ℕ) : ℝ :=
  1/2 + (Real.log f+20) / Real.sqrt N

def C (f : ℕ) : ℝ := eta * Real.log f - 1/16 + 0.60 * delta f

/-- The ordinate sequence counts multiplicities. A denotes the complete
archimedean term excluding log f / 2, and D the real logarithmic derivative
at 2.43. The final inequality is the differentiated Binet estimate. -/
structure Spectrum (N f : ℕ) (χ : DirichletCharacter ℂ f) where
  ordinate : ℕ → ℝ
  A : ℝ
  D : ℝ
  atZero : ℂ
  vertical : ℂ
  formula : Q N χ = centerTerm N f - (∑' j, residue N (ordinate j)) + atZero + vertical
  origin : ‖atZero‖ ≤ 1/2
  contour : ‖vertical‖ ≤ (Real.log f+20)/Real.sqrt N
  identity : HasSum (fun j => poisson (ordinate j))
    (Real.log f / 2 + A + D + delta f * (1/2.43 + 1/1.43))
  binet : A ≤ archBound (if χ.Even then 2.43 else 3.43)

variable {N f : ℕ} {χ : DirichletCharacter ℂ f}

namespace Spectrum
variable (s : Spectrum N f χ)

def leading : ℝ :=
  (Real.log f / 2 + s.A + s.D + delta f * (1/2.43 + 1/1.43))/1.93

theorem sum_bound :
    ‖∑' j, residue N (s.ordinate j)‖ ≤ Real.sqrt N * s.leading := by
  have h := s.identity.summable.mul_left (Real.sqrt N / 1.93)
  have hl : ∀ j, ‖residue N (s.ordinate j)‖ ≤
      Real.sqrt N / 1.93 * poisson (s.ordinate j) := fun j => residue_le _ _
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hl h
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hl h).trans_eq
  rw [tsum_mul_left, s.identity.tsum_eq]
  unfold leading
  ring

theorem direct : ‖Q N χ - centerTerm N f‖ ≤ Real.sqrt N * s.leading + residual N f := by
  rw [s.formula, show centerTerm N f - (∑' j, residue N (s.ordinate j)) +
      s.atZero + s.vertical - centerTerm N f =
      -(∑' j, residue N (s.ordinate j)) + (s.atZero + s.vertical) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
    (add_le_add s.origin s.contour)))
  rw [norm_neg]
  exact s.sum_bound

theorem parity : s.A ≤ if χ.Even then -0.680 else -0.447 := by
  apply s.binet.trans
  split
  · exact gamma_even.le
  · exact gamma_odd.le

theorem leading_bound :
    s.leading ≤ eta * Real.log f + (s.A + s.D) / 1.93 + 0.60 * delta f := by
  unfold leading eta delta
  split <;> norm_num <;> linarith

/-- The only Euler estimate needed for the individual bound. -/
def Euler : Prop := s.D ≤ if f = 1 then 0 else 0.318

theorem bound_A (hs : s.Euler) :
    ‖Q N χ - centerTerm N f‖ ≤ Real.sqrt N * C f + residual N f := by
  have ha : s.A ≤ -0.447 := s.parity.trans (by split <;> norm_num)
  have hb : s.leading ≤ C f := by
    unfold C leading eta delta
    unfold Euler at hs
    split_ifs at hs ⊢ <;> norm_num at hs ha ⊢ <;> linarith
  exact s.direct.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (Real.sqrt_nonneg _)) _)

end Spectrum

end SpectralChen.Intervals.Rows.Quadratic
