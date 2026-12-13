import SpectralChen.Energy
import SpectralChen.Waves

/-!
# Stability of the two costs

An algebraic comparison of two positive roots replaces differentiation.
The quadratic majorants below are chosen so that integrating them only
requires diagonal second moments.
-/

noncomputable section
namespace SpectralChen

def penalty (s x : ℝ) := response s x + response s x ^ 2 * (5/6)

theorem penalty_sub_le {s t x y : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : penalty s x - penalty t y ≤ |x-y| + |t-s| * y := by
  have hu := response_nonneg hs hx
  have hv := response_nonneg ht hy
  have hv' : response t y ≤ y := by
    have hp := (response_cost ht hy).2
    linarith only [hp, sq_nonneg (response t y)]
  unfold penalty
  rcases le_total (response s x) (response t y) with h | h
  · have hsq := pow_le_pow_left₀ hu h 2
    linarith only [hsq, h, abs_nonneg (x-y), mul_nonneg (abs_nonneg (t-s)) hy]
  · have h₁ := mul_le_mul (le_abs_self (t-s)) hv' hv (abs_nonneg _)
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
    linarith only [h₁, h₂, response_eq hs hx, response_eq ht hy, le_abs_self (x-y)]

def charge (s A B : ℝ) := A ^ 2 * penalty s (max (B/A) 0)

lemma scaled_positive_part (A B : ℝ) : A ^ 2 * max (B/A) 0 = max (A*B) 0 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  by_cases h : A = 0
  · simp [h]
  · congr 1
    field_simp

theorem charge_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (A B B' : ℝ) :
    charge s A B' - charge t A B ≤ |A * (B'-B)| + |t-s| * |A*B| := by
  unfold charge
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (penalty_sub_le hs ht
    (le_max_right (B'/A) 0) (le_max_right (B/A) 0)) (sq_nonneg A)
  apply h.trans
  rw [mul_add, mul_left_comm (A ^ 2) |t-s|, scaled_positive_part]
  apply add_le_add
  · rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul,
      mul_sub, scaled_positive_part, scaled_positive_part, mul_sub]
    exact abs_max_sub_max_le_abs _ _ _
  · exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

theorem WaveData.cost_eq_charge (w : WaveData) (m : ℕ) :
    w.G m + w.G₂ m =
      if 3 ≤ m.primeFactorsList.length then charge w.s (w.A m) (w.B m) else 0 := by
  unfold G G₂ h ratio charge penalty
  split
  · ring
  · simp [response]

namespace Wave

def limitRatio : ℝ := (73/250) / c

lemma limitRatio_ge : 1 ≤ limitRatio := by norm_num [limitRatio, c]

lemma ratio_error : |limitRatio - ratio| ≤ 0.000000000000001 := by
  norm_num [limitRatio, ratio, d₀, c, e, gap, j, beta, abs_le]

/-- A majorant for the increase in the cost of the third and higher layers. -/
theorem charge_upper (u v v' : ℝ) :
    charge ratio u v' ≤ charge limitRatio u v +
      (0.000000021 * u^2 + 0.000000001 * v^2 + 12500000 * (v'-v)^2) := by
  have hh := charge_sub_le ratio_ge limitRatio_ge u v v'
  have he := mul_le_mul_of_nonneg_right ratio_error (abs_nonneg (u*v))
  have h₁ : |u * (v'-v)| ≤ 0.00000002 * u^2 + 12500000 * (v'-v)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (u + 25000000 * (v'-v))]
    · linarith only [sq_nonneg (u - 25000000 * (v'-v))]
  have h₂ : |u*v| ≤ (u^2 + v^2) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (u+v), sq_nonneg (u-v)]
  linarith only [hh, he, h₁, h₂, sq_nonneg u, sq_nonneg v]

/-- A majorant for the increase in the long-wave energy. -/
theorem square_upper (z z' : ℝ) :
    z'^2 ≤ z^2 + (0.00000002 * z^2 + 50000001 * (z'-z)^2) := by
  linarith only [sq_nonneg (z - 50000000 * (z'-z))]

end Wave
end SpectralChen
