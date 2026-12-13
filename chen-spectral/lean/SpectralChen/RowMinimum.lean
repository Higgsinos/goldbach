import SpectralChen.Perturbation

/-!
# The least cost of a reflected row

We minimize the diagonal cost among all real coefficients that cover the
prime column and make the compensated quadratic form nonnegative on the
whole plane. No sign restriction on the mixed coefficient is imposed.
-/

noncomputable section
namespace SpectralChen.RowMinimum

variable {γ s r h x y : ℝ}

/-- The minimizing direction for fixed `u = 1` gives necessity. -/
theorem quadratic_iff (hγ : 0 < γ) :
    (∀ u v : ℝ, 0 ≤ x * u * v + y * u ^ 2 + γ * v ^ 2) ↔
      x ^ 2 / (4 * γ) ≤ y := by
  have square (u v : ℝ) :
      x * u * v + y * u ^ 2 + γ * v ^ 2 =
        (y - x ^ 2 / (4 * γ)) * u ^ 2 + γ * (v + x * u / (2 * γ)) ^ 2 := by
    field_simp
    ring
  constructor
  · intro H
    have ht := H 1 (-(x / (2 * γ)))
    rw [square] at ht
    simpa using ht
  · intro H u v
    rw [square]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr H) (sq_nonneg _))
      (mul_nonneg hγ.le (sq_nonneg _))

/-- The multiplier of the prime-column constraint. -/
def eta (γ s h : ℝ) : ℝ := (1 + h / (2 * γ)) / (s + h / (2 * γ))

theorem eta_bounds (hγ : 0 < γ) (hs : 1 < s) (hh : 0 ≤ h) :
    0 < eta γ s h ∧ eta γ s h < 1 := by
  have hs' : 0 < s := by linarith
  unfold eta
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The two constraint slacks and a square account for the entire cost gap. -/
theorem gap_identity (hγ : 0 < γ) (hs : 1 < s) (hh : 0 ≤ h)
    (he : s * h + h ^ 2 / (4 * γ) = r) (x y : ℝ) :
    x + y - h - h ^ 2 / (4 * γ) =
      eta γ s h * (s * x + y - r) +
      (1 - eta γ s h) * (y - x ^ 2 / (4 * γ)) +
      (1 - eta γ s h) * (x - h) ^ 2 / (4 * γ) := by
  have hs' : 0 < s := by linarith
  have hd : 0 < s + h / (2 * γ) := by positivity
  rw [← he]
  unfold eta
  field_simp
  ring

/-- For a nonnegative root the calibration equation already implies `0 ≤ r`. -/
theorem minimum (hγ : 0 < γ) (hs : 1 < s) (hh : 0 ≤ h)
    (he : s * h + h ^ 2 / (4 * γ) = r)
    (hp : r ≤ s * x + y) (hq : x ^ 2 / (4 * γ) ≤ y) :
    h + h ^ 2 / (4 * γ) ≤ x + y ∧
      (x + y = h + h ^ 2 / (4 * γ) ↔ x = h ∧ y = h ^ 2 / (4 * γ)) := by
  obtain ⟨ha, hb⟩ := eta_bounds hγ hs hh
  have hc := sub_pos.mpr hb
  have bound : (1 - eta γ s h) * (x - h) ^ 2 / (4 * γ) ≤
      x + y - h - h ^ 2 / (4 * γ) := by
    rw [gap_identity hγ hs hh he]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hp))
      (mul_nonneg hc.le (sub_nonneg.mpr hq)))
  constructor
  · have hz : 0 ≤ (1 - eta γ s h) * (x - h) ^ 2 / (4 * γ) := by positivity
    linarith only [bound, hz]
  · constructor
    · intro eq
      have hx : x = h := by
        by_contra hne
        have ht := div_pos (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
          (show 0 < 4 * γ by positivity)
        linarith only [eq, bound, ht]
      exact ⟨hx, by linarith only [hx, eq]⟩
    · rintro ⟨rfl, rfl⟩
      rfl

/-- The normalized penalty used in the moment bounds. -/
theorem penalty_minimum (hs : 1 < s) (hr : 0 ≤ r)
    (hp : r ≤ s * x + y)
    (hq : ∀ u v : ℝ, 0 ≤ x * u * v + y * u ^ 2 + (3/10) * v ^ 2) :
    penalty s r ≤ x + y ∧
      (x + y = penalty s r ↔ x = response s r ∧ y = response s r ^ 2 * (5/6)) := by
  have hγ : (0 : ℝ) < 3/10 := by norm_num
  have he : response s r ^ 2 / (4 * (3/10)) = response s r ^ 2 * (5/6) := by ring
  unfold penalty
  rw [← he]
  exact minimum hγ hs (response_nonneg hs.le hr) (by rw [he, response_eq hs.le hr])
    hp ((quadratic_iff hγ).mp hq)

open Wave in
theorem ratio_gt_one : 1 < Wave.ratio := by
  norm_num [ratio, d₀, j, beta, e, gap, c]

/-- The chosen coefficients attain equality in the prime constraint and make
the compensated quadratic form a square. -/
theorem wave_feasible (w : WaveData) (m : ℕ) (hs : 1 ≤ w.s) :
    w.s * w.G m + w.G₂ m = w.excess m ∧
      ∀ u v : ℝ, 0 ≤ w.G m * u * v + w.G₂ m * u ^ 2 + (3/10) * w.A m ^ 2 * v ^ 2 := by
  refine ⟨w.calibrated m hs, fun u v => ?_⟩
  unfold WaveData.G WaveData.G₂
  exact le_of_le_of_eq
    (show 0 ≤ (w.A m * (w.h m * u + (3/5) * v)) ^ 2 * (5/6) by positivity) (by ring)

/-- The actual coefficients minimize the cost even on rows with `A m = 0`. -/
theorem wave_minimum (w : WaveData) (m : ℕ) (hs : 1 < w.s)
    (hp : w.excess m ≤ w.s * x + y)
    (hq : ∀ u v : ℝ, 0 ≤ x * u * v + y * u ^ 2 + (3/10) * w.A m ^ 2 * v ^ 2) :
    w.G m + w.G₂ m ≤ x + y ∧
      (x + y = w.G m + w.G₂ m ↔ x = w.G m ∧ y = w.G₂ m) := by
  by_cases ha : w.A m = 0
  · have hx : x = 0 := by
      by_contra hne
      have ht := hq 1 (-(y + 1) / x)
      rw [ha, mul_one, mul_div_cancel₀ _ hne] at ht
      linarith
    have hy : 0 ≤ y := by simpa using hq 1 0
    simp [WaveData.G, WaveData.G₂, ha, hx, hy]
  have hγ : 0 < (3/10 : ℝ) * w.A m ^ 2 := by positivity
  have he : w.G m ^ 2 / (4 * ((3/10) * w.A m ^ 2)) = w.G₂ m := by
    unfold WaveData.G WaveData.G₂
    field_simp
    ring
  rw [← he]
  exact minimum hγ hs (w.G_nonneg m hs.le) (by rw [he, w.calibrated m hs.le])
    hp ((quadratic_iff hγ).mp hq)

end SpectralChen.RowMinimum
