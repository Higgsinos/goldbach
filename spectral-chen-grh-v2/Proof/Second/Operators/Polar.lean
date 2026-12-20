import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-! The real symmetric star matrix records a family of couplings to one common
coordinate. Its nonzero spectrum is supported on the two-dimensional span of
the common coordinate and the vector of couplings. -/

open scoped BigOperators Matrix

namespace Second.Operators
noncomputable section

/-- The distinguished coordinate is `none`; the other coordinates are the leaf set. -/
def star {ι : Type*} (w : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ
  | none, some i => w i
  | some i, none => w i
  | _, _ => 0

/-- Squared Euclidean mass of the couplings. -/
def powerMass {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

variable {ι : Type*} (w : ι → ℝ)

@[simp] theorem star_none_none : star w none none = 0 := rfl
@[simp] theorem star_none_some (i : ι) : star w none (some i) = w i := rfl
@[simp] theorem star_some_none (i : ι) : star w (some i) none = w i := rfl
@[simp] theorem star_some_some (i j : ι) : star w (some i) (some j) = 0 := rfl

theorem star_symm : (star w).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  cases i <;> cases j <;> rfl

variable [Fintype ι]

@[simp] theorem star_mul_none_none : (star w * star w) none none = powerMass w := by
  simp [Matrix.mul_apply, Fintype.sum_option, powerMass, pow_two]

@[simp] theorem star_mul_none_some (j : ι) : (star w * star w) none (some j) = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_option]

@[simp] theorem star_mul_some_none (i : ι) : (star w * star w) (some i) none = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_option]

@[simp] theorem star_mul_some_some (i j : ι) :
    (star w * star w) (some i) (some j) = w i * w j := by
  simp [Matrix.mul_apply, Fintype.sum_option]

theorem star_cube [DecidableEq ι] : star w ^ 3 = powerMass w • star w := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_option, ← Finset.mul_sum, powerMass, pow_two,
      mul_left_comm, mul_comm]

theorem star_trace : Matrix.trace (star w) = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_option]

theorem star_trace_sq [DecidableEq ι] : Matrix.trace (star w ^ 2) = 2 * powerMass w := by
  rw [pow_two]
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_option, powerMass, pow_two, two_mul]

end
end Second.Operators

