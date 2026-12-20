import SpectralChen.Reflection.GlobalOrderedArchGamma
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SmoothingLimit DirichletPoisson BetaKernel EulerFactorBounds DigammaBounds
open PoissonMassBound PrimitiveQuadraticBound SignedReflection.Targets
open scoped Classical
set_option maxHeartbeats 1200000

theorem cubic_marked {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (g : GRH) (hq : q≠1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2≤x) :
    ‖psiReal χ x‖ ≤ ((50/193:ℝ)*log (q:ℝ)+fee χ*(100/193))*(sqrt x+12/x)+1/2+12/(7*x) := by
  let F := GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W x))
  let T := fun j => smoothlimit_laplace (W x) (GoldbachR581.dirichletTrivialZero χ j)
  have hh := critical_bound g.complete hp hx
  have hn := (norm_tsum_le_tsum_norm hh.1).trans hh.2
  change ‖∑' z, F z‖ ≤ _ at hn
  have hx0 : 0<x := by linarith
  have hc := mul_le_mul_of_nonneg_left (marked_mass g hq hp)
    (show 0 ≤ (sqrt x+12/x)*(100/193) by positivity)
  have ht : ‖∑' j, T j‖ ≤ 1/2+12/(7*x) := (trivsharp χ hx).2.2
  have hpsi := smoothlimit_gm_continuous_formula g.complete hp (Complex.continuous_ofReal.comp (betalap_window_continuous x))
    (Real.log_pos (by norm_num : (1:ℝ)<4/3)) (BetaWindow.support hx) hh.1
  change smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = _ at hpsi
  rw [real_sum χ hx, ite_eq_right hq,zero_sub] at hpsi
  change psiReal χ x = -(∑' j,T j) - (∑' z,F z) at hpsi
  have hsum := norm_sub_le (-(∑' j,T j)) (∑' z,F z)
  rw [norm_neg] at hsum
  rw [hpsi]
  linarith only [hn,hc,ht,hsum]


def tail (N f : ℕ) := 1/2+(log f+70)*(N:ℝ)^(-(1/4:ℝ))

theorem nonprincipal {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (g : GRH) (hq : q ≠ 1) (hp : χ.IsPrimitive) (hN : 16 ≤ (N:ℝ)) :
    ‖Q N χ - centerTerm N q‖ ≤ √N*(eta*log q+fee χ*(100/193)) + tail N q := by
  have hn : 0 < N := Nat.cast_pos.mp (by linarith : 0 < (N:ℝ))
  rw [Q_eq_closed hn,centerTerm,delta,ite_eq_right hq,zero_mul,Complex.ofReal_zero,sub_zero]
  unfold eta tail
  generalize (N:ℝ) = x at hN ⊢
  have hx : 0 < x := by linarith
  have hlarge := hN
  have hlq := log_natCast_nonneg q
  have hpow : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h := cubic_marked g hq hp (show 2≤x by linarith)
  have h4 : (4:ℝ) ≤ x^(3/4:ℝ) := by
    calc
      _ ≤ (16:ℝ)^(3/4:ℝ) := by
        rw [show (3/4:ℝ) = (1/4:ℝ)*(3:ℕ) by norm_num,rpow_mul (by norm_num : (0:ℝ)≤16),hpow]
        norm_num
      _ ≤ _ := rpow_le_rpow (by norm_num) hlarge (by norm_num)
  have h4x : 4/x ≤ x^(-(1/4:ℝ)) := by
    apply (div_le_iff₀ hx).mpr
    calc
      4 ≤ x^(3/4:ℝ) := h4
      _ = x^(-(1/4:ℝ) + 1) := by norm_num
      _ = x^(-(1/4:ℝ))*x := by rw [rpow_add hx, rpow_one]
  have hT : 12/(7*x) ≤ 70*(4/x) := by
    rw [show 12/(7*x)=(12/7)/x by ring,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hx.le
  have hm : ((50/193:ℝ)*log (q:ℝ)+fee χ*(100/193))*(12/x) ≤ log (q:ℝ)*(4/x) := by
    rw [←mul_div_assoc _ 12 x,←mul_div_assoc _ 4 x]
    exact div_le_div_of_nonneg_right (by linarith only [hlq,fee_le χ]) hx.le
  have hm' := mul_le_mul_of_nonneg_left h4x (show 0≤log (q:ℝ)+70 by linarith)
  linarith only [h,hT,hm,hm']

end SpectralChen.Intervals.Rows.Quadratic.Mark
