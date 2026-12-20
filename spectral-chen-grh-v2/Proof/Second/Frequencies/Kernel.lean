import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Alternating factor frequencies

The two real planes have angular speeds 1/2 and 3/2. The square of
their sum is a trigonometric polynomial of degree three. -/

noncomputable section
namespace Second.Frequencies

open Real Finset

def skew (x : ℝ) : ℝ :=
  2 / √3 * (sin (x/2) + sin (3*(x/2))/6)

theorem skew_zero : skew 0 = 0 := by simp [skew]

theorem skew_neg (x : ℝ) : skew (-x) = -skew x := by
  simp only [skew, neg_div, mul_neg, sin_neg]
  ring

theorem skew_swap (x y : ℝ) : skew (x-y) = -skew (y-x) := by
  rw [← skew_neg, neg_sub]

/-- This displays the two alternating planes before squaring. -/
theorem skew_planes (x y : ℝ) :
    skew (x-y) = 2 / √3 *
      ((sin (x/2)*cos (y/2)-cos (x/2)*sin (y/2)) +
       (sin (3*(x/2))*cos (3*(y/2))-cos (3*(x/2))*sin (3*(y/2)))/6) := by
  rw [skew, sub_div, mul_sub, sin_sub, sin_sub]

theorem skew_sq (x : ℝ) :
    skew x ^ 2 = (1-cos x)*(7+2*cos x)^2/54 := by
  have hc : cos x = 1-2*sin (x/2)^2 := by
    have h := cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h
    linarith only [h, sin_sq_add_cos_sq (x/2)]
  rw [skew, mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      sin_three_mul, hc]
  ring

theorem skew_sq_le_one (x : ℝ) : skew x ^ 2 ≤ 1 := by
  rw [skew_sq]
  have h : 0 ≤ (2*cos x + 1)^2 * (5+cos x) :=
    mul_nonneg (sq_nonneg _) (by linarith only [neg_one_le_cos x])
  linarith only [h]

theorem skew_sq_modes (x : ℝ) :
    skew x ^ 2 = 37/54 - 4/9*cos x - 2/9*cos (2*x) - 1/54*cos (3*x) := by
  rw [skew_sq, cos_two_mul, cos_three_mul]
  ring

variable {ι : Type*}

def power (s : Finset ι) (w t : ι → ℝ) (k : ℝ) : ℝ :=
  (∑ i ∈ s, w i * cos (k*t i))^2 + (∑ i ∈ s, w i * sin (k*t i))^2

theorem power_nonneg (s : Finset ι) (w t : ι → ℝ) (k : ℝ) :
    0 ≤ power s w t k := by unfold power; positivity

theorem power_eq (s : Finset ι) (w t : ι → ℝ) (k : ℝ) :
    power s w t k = ∑ i ∈ s, ∑ j ∈ s, w i * w j * cos (k*(t i-t j)) := by
  unfold power
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sub, cos_sub]
  ring

/-- The trace divided by two, with zero diagonal included. -/
def pairEnergy (s : Finset ι) (w t : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s, w i * w j * skew (t i - t j) ^ 2) / 2

theorem pairEnergy_eq (s : Finset ι) (w t : ι → ℝ) :
    pairEnergy s w t =
      (37/54*(∑ i ∈ s, w i)^2 - 4/9*power s w t 1 -
       2/9*power s w t 2 - 1/54*power s w t 3)/2 := by
  rw [pairEnergy, power_eq, power_eq, power_eq, sq, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [skew_sq_modes, one_mul]
  ring

theorem pairEnergy_upper (s : Finset ι) (w t : ι → ℝ) :
    pairEnergy s w t ≤ 37/108*(∑ i ∈ s, w i)^2 := by
  rw [pairEnergy_eq]
  linarith only [power_nonneg s w t 1, power_nonneg s w t 2,
    power_nonneg s w t 3]

theorem pairEnergy_dimension (s : Finset ι) (t : ι → ℝ) (hs : s.card ≤ 12) :
    pairEnergy s (fun _ => 1) t ≤ 37/108*12^2 := by
  have u := pairEnergy_upper s (fun _ => 1) t
  simp only [sum_const, nsmul_eq_mul, mul_one] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) 2) (by norm_num))

/-- Real mode powers are kept with their negative signs. -/
theorem pairEnergy_lower (s : Finset ι) (w t : ι → ℝ)
    {a b c d : ℝ} (ha : 0 ≤ a) (hz : a ≤ ∑ i ∈ s, w i)
    (h1 : power s w t 1 ≤ b^2) (h2 : power s w t 2 ≤ c^2)
    (h3 : power s w t 3 ≤ d^2) :
    (37/54*a^2 - 4/9*b^2 - 2/9*c^2 - 1/54*d^2)/2 ≤ pairEnergy s w t := by
  rw [pairEnergy_eq]
  linarith only [pow_le_pow_left₀ ha hz 2,h1,h2,h3]

end Second.Frequencies

