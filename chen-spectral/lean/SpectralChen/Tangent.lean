import SpectralChen.Perturbation

/-!
# Rational support for the high-layer cost

The difference between the squared supporting line and the cost factors
as a square times a nonnegative polynomial. This proof also covers the
origin and requires no derivative at that point.
-/

noncomputable section
namespace SpectralChen

def tangentH (s z : ℝ) := (z+1)^2 / (4 * (3/10) * z * (z+2) * (s+z)^2)
def tangentU (s z : ℝ) := (3/10) * z * (z^2 + 3*z + 2*s) / (z+1)

variable {s z : ℝ}

theorem tangentH_pos (hs : 1 ≤ s) (hz : 0 < z) : 0 < tangentH s z := by
  have : 0 < s := by linarith
  unfold tangentH
  positivity

theorem tangentU_pos (hs : 1 ≤ s) (hz : 0 < z) : 0 < tangentU s z := by
  have : 0 < s := by linarith
  unfold tangentU
  positivity

theorem tangent_factorization (s z t : ℝ) :
    ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s))^2 -
      4 * z * (z+2) * (s+z)^2 * t * (t+2) =
    (t-z)^2 * ((z+1)^2 * t^2 + (4*s+2*z) * (z+1)^2 * t +
      (z^2 + 3*z + 2*s)^2) := by
  ring

theorem tangent_support (hs : 1 ≤ s) (hz : 0 < z) {r : ℝ} (hr : 0 ≤ r) :
    penalty s r ≤ tangentH s z * (r + tangentU s z)^2 := by
  let t := 5/3 * response s r
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (response_nonneg hs hr)
  have hs' : 0 < s := by linarith
  have he : r = 3/10 * t * (t + 2*s) := by
    dsimp [t]
    linarith only [response_eq hs hr]
  have hp : penalty s r = 3/10 * t * (t+2) := by
    unfold penalty
    dsimp [t]
    ring
  have hl : (z+1) * (r + tangentU s z) =
      3/10 * ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s)) := by
    rw [he, tangentU]
    have hz' : 0 < z+1 := by positivity
    field_simp
  rw [tangentH, div_mul_eq_mul_div, ← mul_pow, hl, hp]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← sub_nonneg]
  have h : 0 ≤ ((z+1) * (t * (t+2*s)) + z * (z^2 + 3*z + 2*s))^2 -
      4 * z * (z+2) * (s+z)^2 * t * (t+2) := by
    rw [tangent_factorization]
    positivity
  linarith only [h]

/-- The support used after conditioning on a high-layer cell. -/
theorem tangent_charge (hs : 1 ≤ s) (hz : 0 < z) (A B : ℝ) :
    charge s A B ≤ tangentH s z * (tangentU s z * A + B)^2 := by
  have hr := mul_nonneg (tangentH_pos hs hz).le (sq_nonneg (tangentU s z * A + B))
  by_cases ha : A = 0
  · simpa [charge, ha] using hr
  rcases le_total (B/A) 0 with h | h
  · simpa [charge, max_eq_right h, penalty, response] using hr
  rw [charge, max_eq_left h]
  refine (mul_le_mul_of_nonneg_left (tangent_support hs hz h) (sq_nonneg A)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow, mul_add, mul_div_cancel₀ B ha]
  ring

theorem tangent_rounded {K : ℝ} (hs : 1 ≤ s) (hz : 0 < z) (hK : tangentH s z ≤ K)
    (A B : ℝ) : charge s A B ≤ K * (tangentU s z * A + B)^2 :=
  (tangent_charge hs hz A B).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

end SpectralChen
