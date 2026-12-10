import Linnik.Weights
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! # The compact sine-square Fourier pole

The model on an ordinary arc is `N` times this kernel at `u = N * β`.
The explicit bound isolates the three removable points `u = 0, ±1`.
-/

open MeasureTheory
open scoped Interval

namespace Linnik

noncomputable section

def phaseSlope : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem phaseSlope_ne_zero : phaseSlope ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

lemma phase_eq_exp_slope (u : ℝ) : fourierPhase u = Complex.exp (phaseSlope * u) := by
  unfold fourierPhase phaseSlope
  congr 1
  push_cast
  ring

lemma phase_add (u v : ℝ) : fourierPhase (u + v) = fourierPhase u * fourierPhase v := by
  simp only [phase_eq_exp_slope, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phase_one : fourierPhase 1 = 1 := by
  rw [phase_eq_exp_slope]
  simp [phaseSlope]

lemma phase_zero : fourierPhase 0 = 1 := by simp [phase_eq_exp_slope]

lemma phase_neg_one : fourierPhase (-1) = 1 := by
  have h := phase_add 1 (-1)
  simpa [phase_one, phase_zero] using h.symm

lemma phase_continuous (u : ℝ) : Continuous (fun t : ℝ => fourierPhase (u * t)) := by
  simp only [phase_eq_exp_slope]
  fun_prop

lemma phase_integral {u : ℝ} (hu : u ≠ 0) :
    (∫ t in (0 : ℝ)..1, fourierPhase (u * t)) = (fourierPhase u - 1) / (phaseSlope * u) := by
  have hnonzero : phaseSlope * (u : ℂ) ≠ 0 :=
    mul_ne_zero phaseSlope_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  simp only [phase_eq_exp_slope, Complex.ofReal_mul, ← mul_assoc]
  rw [integral_exp_mul_complex hnonzero]
  simp

def sineFourierKernel (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * t) : ℂ) ^ 2 * fourierPhase (u * t)

private theorem sine_square_phase (t : ℝ) :
    (Real.sin (Real.pi * t) : ℂ) ^ 2 =
      (1 : ℂ) / 2 - (fourierPhase t + fourierPhase (-t)) / 4 := by
  have hcos : Complex.cos (2 * ((Real.pi * t : ℝ) : ℂ)) =
      (fourierPhase t + fourierPhase (-t)) / 2 := by
    have hp : (2 : ℂ) * ↑(Real.pi * t) = ↑(2 * Real.pi * t : ℝ) := by
      push_cast
      ring
    have hn : -(↑(2 * Real.pi * t : ℝ) : ℂ) = ↑(2 * Real.pi * (-t) : ℝ) := by
      push_cast
      ring
    unfold Complex.cos fourierPhase
    rw [hp, hn]
  have hs := Complex.cos_two_mul_eq_one_sub ((Real.pi * t : ℝ) : ℂ)
  rw [hcos, ← Complex.ofReal_sin] at hs
  linear_combination (1 / 2 : ℂ) * hs

theorem sineFourierKernel_eq {u : ℝ} (hu : u ≠ 0) (hp : u ≠ 1) (hm : u ≠ -1) :
    sineFourierKernel u =
      (1 - fourierPhase u) / (2 * phaseSlope * (u : ℂ) * ((u : ℂ)^2 - 1)) := by
  let J (s : ℝ) := ∫ t in (0 : ℝ)..1, fourierPhase (s * t)
  have hf (s : ℝ) : IntervalIntegrable (fun t => fourierPhase (s * t)) volume 0 1 :=
    (phase_continuous s).intervalIntegrable 0 1
  have hphase (t : ℝ) :
      (Real.sin (Real.pi * t) : ℂ) ^ 2 * fourierPhase (u * t) =
        (1 / 2 : ℂ) * fourierPhase (u * t) -
        (1 / 4 : ℂ) * (fourierPhase ((u + 1) * t) + fourierPhase ((u - 1) * t)) := by
    have hplus : fourierPhase ((u + 1) * t) = fourierPhase (u * t) * fourierPhase t := by
      rw [add_mul, one_mul, phase_add]
    have hminus : fourierPhase ((u - 1) * t) = fourierPhase (u * t) * fourierPhase (-t) := by
      rw [sub_mul, one_mul, sub_eq_add_neg, phase_add]
    rw [sine_square_phase, hplus, hminus]
    ring
  have hdecomp : sineFourierKernel u = (1 / 2 : ℂ) * J u -
      (1 / 4 : ℂ) * (J (u + 1) + J (u - 1)) := by
    simp only [sineFourierKernel, hphase]
    rw [intervalIntegral.integral_sub ((hf u).const_mul _) (((hf (u + 1)).add (hf (u - 1))).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf (u + 1)) (hf (u - 1))]
  have hp0 : u + 1 ≠ 0 := by intro h; apply hm; linarith
  have hm0 : u - 1 ≠ 0 := by intro h; apply hp; linarith
  have hnC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hpC : (u : ℂ) + 1 ≠ 0 := by exact_mod_cast hp0
  have hmC : (u : ℂ) - 1 ≠ 0 := by exact_mod_cast hm0
  rw [hdecomp]
  dsimp [J]
  rw [phase_integral hu, phase_integral hp0, phase_integral hm0]
  have hplus : fourierPhase (u + 1) = fourierPhase u := by
    rw [phase_add, phase_one, mul_one]
  have hminus : fourierPhase (u - 1) = fourierPhase u := by
    rw [sub_eq_add_neg, phase_add, phase_neg_one, mul_one]
  rw [hplus, hminus]
  push_cast
  rw [show (u : ℂ)^2 - 1 = ((u : ℂ) + 1) * ((u : ℂ) - 1) by ring]
  field_simp [phaseSlope_ne_zero, hnC, hpC, hmC]; ring

theorem sineFourierKernel_norm_le {u : ℝ} (hu : u ≠ 0) (hp : u ≠ 1) (hm : u ≠ -1) :
    ‖sineFourierKernel u‖ ≤ 1 / (2 * Real.pi * |u| * |u^2 - 1|) := by
  have hnum : ‖1 - fourierPhase u‖ ≤ (2 : ℝ) := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖fourierPhase u‖ := norm_sub_le _ _
      _ = 2 := by simp [fourierPhase_norm]; norm_num
  have hs : ‖phaseSlope‖ = 2 * Real.pi := by
    simp [phaseSlope, Complex.norm_real, abs_of_pos Real.pi_pos]
  have hu_abs : 0 < |u| := abs_pos.mpr hu
  have hp_abs : 0 < |u^2 - 1| := by
    apply abs_pos.mpr
    rw [show u^2 - 1 = (u - 1) * (u + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hp) (by intro h; apply hm; linarith)
  rw [sineFourierKernel_eq hu hp hm, norm_div]
  simp only [norm_mul, Complex.norm_two, hs, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 2 / (2 * (2 * Real.pi) * |u| * |u^2 - 1|) := by
      apply div_le_div_of_nonneg_right hnum
      positivity
    _ = _ := by
      have hd : 2 * Real.pi * |u| * |u^2 - 1| ≠ 0 := by positivity
      rw [show 2 * (2 * Real.pi) * |u| * |u^2 - 1| =
        2 * (2 * Real.pi * |u| * |u^2 - 1|) by ring]
      field_simp [hd]

end

end Linnik
