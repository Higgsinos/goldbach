import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! An exact relative resolvent formula.  Subtracting the uncoupled
operator before taking the trace removes every unused direction. -/
namespace Second.Operators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pencil (a t : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  a • (1 : Matrix ι ι ℝ) + t • S

def relative (a t : ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  Matrix.trace ((pencil a t S)⁻¹ - a⁻¹ • (1 : Matrix ι ι ℝ))

private theorem pencil_times {a t D : ℝ} {S : Matrix ι ι ℝ}
    (hS : S ^ 3 = D • S) (x y z : ℝ) :
    pencil a t S * (x • (1 : Matrix ι ι ℝ) + y • S + z • S ^ 2) =
      (a*x) • (1 : Matrix ι ι ℝ) + (a*y+t*x+t*z*D) • S + (a*z+t*y) • S ^ 2 := by
  have hc : S * S ^ 2 = D • S := by rw [← pow_succ', hS]
  simp only [pencil, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hc, ← pow_two, smul_smul, add_smul]
  module

theorem inverse_formula {a t D : ℝ} {S : Matrix ι ι ℝ}
    (hS : S ^ 3 = D • S) (ha : a ≠ 0) (h : a^2 - t^2*D ≠ 0) :
    (pencil a t S)⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) +
      (-t/(a^2-t^2*D)) • S + (t^2/(a*(a^2-t^2*D))) • S^2 := by
  apply Matrix.inv_eq_right_inv
  rw [pencil_times hS]
  have h₁ : a*(-t/(a^2-t^2*D)) + t*a⁻¹ + t*(t^2/(a*(a^2-t^2*D)))*D = 0 := by
    field_simp
    ring
  have h₂ : a*(t^2/(a*(a^2-t^2*D))) + t*(-t/(a^2-t^2*D)) = 0 := by
    field_simp
    ring
  rw [mul_inv_cancel₀ ha, h₁, h₂, zero_smul, zero_smul, one_smul, add_zero, add_zero]

theorem relative_formula {a t D : ℝ} {S : Matrix ι ι ℝ}
    (hS : S ^ 3 = D • S) (h₁ : Matrix.trace S = 0) (h₂ : Matrix.trace (S ^ 2) = 2*D)
    (ha : 0 < a) (hc : t^2*D < a^2) :
    relative a t S = 2*t^2*D/(a*(a^2-t^2*D)) := by
  unfold relative
  rw [inverse_formula hS ha.ne' (sub_ne_zero.mpr hc.ne')]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, h₁, h₂]
  simp only [smul_eq_mul]
  ring

end
end Second.Operators
