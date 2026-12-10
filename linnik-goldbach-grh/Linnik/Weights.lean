import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Prime.Basic
import Linnik.Budget

/-! # Normalizations of the prime sums and representation coefficients -/

open scoped BigOperators
open MeasureTheory

namespace Linnik

noncomputable section

def fourierPhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

def energy (N : ℕ) : ℝ := 3 * (N : ℝ) / 8

def sineWeight (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ (N : ℝ) then (Real.sin (Real.pi * x / (N : ℝ))) ^ 2 else 0

def primeSum (N : ℕ) (a : ℝ) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    ((Real.log (p : ℝ) * sineWeight N p : ℝ) : ℂ) * fourierPhase ((p : ℝ) * a)

def equalLength (N : ℕ) : ℕ := (N / 8).log2

def fejerLength (N : ℕ) : ℕ := ((101 * N) / 800).log2

def dyadicAverage (N : ℕ) (a : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (equalLength N), fourierPhase ((2 : ℝ) ^ (j + 1) * a)) /
    (equalLength N : ℂ)

def fejerBlock (a : ℝ) : ℂ :=
  (fourierPhase a + fourierPhase (2 * a) + fourierPhase (4 * a)) / 3

def fejerAverage (N : ℕ) (a : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (fejerLength N - 2), fejerBlock ((2 : ℝ) ^ (j + 1) * a)) /
    ((fejerLength N - 2 : ℕ) : ℂ)

def signedPolynomial (d : ℕ) (z : ℂ) : ℂ :=
  z ^ (12 - d) * ((z - 1 / 5) / (4 / 5)) ^ d

def periodMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem fourierPhase_norm (x : ℝ) : ‖fourierPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem energy_pos {N : ℕ} (hN : 0 < N) : 0 < energy N := by
  have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold energy
  positivity

/-- The normalized moment of the eighteen-power paper, integrated over one period. -/
def weightedMoment9 (N : ℕ) : ℝ :=
  normalizedM9 periodMeasure (primeSum N) (dyadicAverage N) (energy N)

def firstMomentLoss (N : ℕ) : ℝ :=
  2 * Real.pi ^ 2 / 3 *
    (3 / (16 * (equalLength N : ℝ)) + 9 / (2 * (equalLength N : ℝ) ^ 2)) +
    2 * (Real.log (N : ℝ)) ^ 2 / (Real.pi * Real.sqrt (N : ℝ))

def coefficient (N : ℕ) (F : ℝ → ℂ) : ℝ :=
  normalizedCoefficientOn periodMeasure (primeSum N) F
    (fun a => fourierPhase (-(N : ℝ) * a)) (energy N) Set.univ

def coefficient17 (N : ℕ) : ℝ :=
  coefficient N (fun a => dyadicAverage N a ^ 17)

def coefficient12 (N d : ℕ) : ℝ :=
  coefficient N (fun a => signedPolynomial d (fejerAverage N a))

def primeMeasure (N : ℕ) : Measure ℝ :=
  normalizedPrimeMeasure periodMeasure (primeSum N) (energy N)

def phaseAt (N : ℕ) (a : ℝ) : ℂ := fourierPhase (-(N : ℝ) * a)

def coefficientOn (N : ℕ) (F : ℝ → ℂ) (arc : Set ℝ) : ℝ :=
  normalizedCoefficientOn periodMeasure (primeSum N) F (phaseAt N) (energy N) arc

def coefficientDensity (N : ℕ) (F : ℝ → ℂ) (a : ℝ) : ℂ :=
  primeSum N a ^ 2 * F a * phaseAt N a / ((2 * energy N : ℝ) : ℂ)

theorem coefficient_split_compl {N : ℕ} {F : ℝ → ℂ} {arc : Set ℝ}
    (hArc : MeasurableSet arc) (hInt : Integrable (coefficientDensity N F) periodMeasure) :
    coefficient N F = coefficientOn N F arc + coefficientOn N F arcᶜ := by
  change (∫ a in Set.univ, coefficientDensity N F a ∂periodMeasure).re =
    (∫ a in arc, coefficientDensity N F a ∂periodMeasure).re +
    (∫ a in arcᶜ, coefficientDensity N F a ∂periodMeasure).re
  rw [Measure.restrict_univ, ← integral_add_compl hArc hInt]
  rfl

end

end Linnik
