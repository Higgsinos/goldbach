import Second.Operators.Polar
import Second.Operators.Pencil
import Second.Rows.Traces
import Mathlib.Analysis.Real.Sqrt

/-! Two traces on the same self-adjoint dilation.  The trace of the
uncoupled identity is accounted for on the factor space.  All comparisons
below follow an equality, including on the negative branch of the weight. -/
namespace Second.Operators
noncomputable section
open Second.Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem star_read (w : ι → ℝ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (h : s * powerMass w < a^2) :
    relative a (Real.sqrt s) (star w) = 2*s*powerMass w/(a*(a^2-s*powerMass w)) := by
  have hb : Real.sqrt s ^ 2 * powerMass w < a^2 := by rwa [Real.sq_sqrt hs]
  rw [relative_formula (star_cube w) (star_trace w) (star_trace_sq w) ha hb, Real.sq_sqrt hs]

/-- The radial representative is a two-coordinate matrix.  The mass of
the radial representative will be replaced by a sum over actual pairs. -/
def radial (D : ℝ) (_ : Unit) : ℝ := Real.sqrt D

theorem radial_mass {D : ℝ} (h : 0 ≤ D) : powerMass (radial D) = D := by
  simp [powerMass, radial, Real.sq_sqrt h]

theorem radial_read (w : ι → ℝ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (h : s * powerMass w < a^2) :
    relative a (Real.sqrt s) (star (radial (powerMass w))) =
      relative a (Real.sqrt s) (star w) := by
  have he := radial_mass (D:=powerMass w) (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
  rw [star_read w ha hs h, star_read _ ha hs (by rwa [he]), he]

def readC (θ : ℝ) (ell : ℕ) (s : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  cPlus θ * ell -
    ∑ j ∈ s, 2 * cPlus θ * relative 2 (Real.sqrt (deltaSq θ)) (star (radial (x j)))

def readB (θ : ℝ) (ell : ℕ) (D : ℝ) : ℝ :=
  cMinus θ * ell + cMinus θ * relative 1 (Real.sqrt (epsilonSq θ)) (star (radial D))

theorem readC_eq {θ : ℝ} {s : Finset ℕ} {x : ℕ → ℝ} (ell : ℕ)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hx : ∀ j ∈ s, 0 ≤ x j)
    (hcap : deltaSq θ * pairMass s x ≤ 896/1000) :
    readC θ ell s x = traceC θ ell s x := by
  unfold readC traceC correctionCTrace
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he := radial_mass (hx j hj)
  have hc : deltaSq θ * powerMass (radial (x j)) < (2:ℝ)^2 := by
    rw [he]
    exact lt_of_le_of_lt (delta_mass ht hu hx hcap j hj) (by norm_num)
  rw [star_read _ (by norm_num) (parameter_bounds ht hu).2.2.1 hc, he]
  have h₀ : 0 < 4 - deltaSq θ * x j := by linarith [delta_mass ht hu hx hcap j hj]
  norm_num
  field_simp

theorem readB_eq {θ D : ℝ} (ell : ℕ)
    (ht : 0 ≤ θ) (hu : θ ≤ 11/5000) (hD : 0 ≤ D)
    (hcap : epsilonSq θ * D ≤ 55/10000) :
    readB θ ell D = traceB θ ell D := by
  have he := radial_mass hD
  have hc : epsilonSq θ * powerMass (radial D) < (1:ℝ)^2 := by
    rw [he]
    exact lt_of_le_of_lt hcap (by norm_num)
  unfold readB traceB correctionBTrace
  rw [star_read _ (by norm_num) (parameter_bounds ht hu).2.2.2.1 hc, he]
  ring

theorem readB_zero (θ : ℝ) (ell : ℕ) : readB θ ell 0 = cMinus θ * ell := by
  have he := radial_mass (D:=0) le_rfl
  have hc : Real.sqrt (epsilonSq θ) ^ 2 * powerMass (radial 0) < (1:ℝ)^2 := by
    rw [he]
    norm_num
  unfold readB
  rw [relative_formula (star_cube _) (star_trace _) (star_trace_sq _) (by norm_num) hc, he]
  ring

end
end Second.Operators
