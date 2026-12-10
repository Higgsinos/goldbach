import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The strip certificate from `verifySmallValueBound` in `verify-dirichlet.mjs`.
The strip envelopes are exact rationals, so no rounding to a fixed denominator
is needed. -/

namespace GaussianLinnik

local notation "correction" => (7 / 25)
local notation "radius" => (774 / 1000)
local notation "limit" => (165 / 1000)
local notation "largeCoeff" => (923879 / 1000000)
local notation "smallCoeff" => (382683 / 1000000)
local notation "diagonalCoeff" => (707106 / 1000000)

private def stripLower (i : ℕ) : ℚ := (i : ℚ) / 1000
private def stripUpper (i : ℕ) : ℚ := ((i : ℚ) + 1) / 1000

private def projectionEnvelope (i : ℕ) (a b threshold : ℚ) : ℚ :=
  (threshold - stripLower i * b) / a

private def positiveEnvelope (i : ℕ) : ℚ :=
  min radius (min (projectionEnvelope i largeCoeff smallCoeff (757 / 1000))
    (min (projectionEnvelope i diagonalCoeff diagonalCoeff (663 / 1000))
      (projectionEnvelope i smallCoeff largeCoeff (601 / 1000))))

private def negativeEnvelope (i : ℕ) : ℚ :=
  min radius (min (projectionEnvelope i smallCoeff largeCoeff (619 / 1000))
    (min (projectionEnvelope i diagonalCoeff diagonalCoeff (640 / 1000)) (677 / 1000)))

private def stripSquare (i : ℕ) : ℚ :=
  min (radius ^ 2) ((max (positiveEnvelope i) (negativeEnvelope i)) ^ 2 + stripUpper i ^ 2)

private def stripPasses (i : ℕ) : Bool :=
  let U := stripSquare i
  decide (U < (correction : ℚ) ∨
    U ^ 3 * ((U - correction) ^ 2 + 4 * correction * stripUpper i ^ 2) < limit ^ 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem stripTable : (List.range 583).all stripPasses = true := by
  decide +kernel

private theorem strip_cover {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hyn : y ≤ (n : ℝ) / 1000)
    (hn : 0 < n) :
    ∃ i < n, (i : ℝ) / 1000 ≤ y ∧ y ≤ ((i : ℝ) + 1) / 1000 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have htop : y ≤ ((n : ℝ) + 1) / 1000 := by simpa using hyn
    by_cases h : y ≤ (n : ℝ) / 1000
    · by_cases hn' : 0 < n
      · obtain ⟨i, hi, hlo, hhi⟩ := ih h hn'
        exact ⟨i, by omega, hlo, hhi⟩
      · have hn0 : n = 0 := by omega
        exact ⟨n, by omega, by simpa [hn0] using hy, htop⟩
    · exact ⟨n, by omega, le_of_not_ge h, htop⟩

private theorem le_projectionEnvelope {i : ℕ} {x y : ℝ} {a b threshold : ℚ}
    (hy : (stripLower i : ℝ) ≤ y) (ha : 0 < (a : ℝ)) (hb : 0 ≤ (b : ℝ))
    (hproj : (a : ℝ) * x + (b : ℝ) * y ≤ (threshold : ℝ)) :
    x ≤ (projectionEnvelope i a b threshold : ℝ) := by
  simp only [projectionEnvelope, Rat.cast_div, Rat.cast_sub, Rat.cast_mul]
  apply (le_div_iff₀ ha).2
  have h := mul_le_mul_of_nonneg_right hy hb
  linarith only [hproj, h]

private theorem square_le_strip {x y : ℝ} {i : ℕ}
    (hy : 0 ≤ y) (hlo : (stripLower i : ℝ) ≤ y) (hhi : y ≤ (stripUpper i : ℝ))
    (hrad : x ^ 2 + y ^ 2 ≤ (radius : ℝ) ^ 2)
    (h1 : largeCoeff * x + smallCoeff * y ≤ (757 / 1000 : ℝ))
    (h2 : diagonalCoeff * x + diagonalCoeff * y ≤ (663 / 1000 : ℝ))
    (h3 : smallCoeff * x + largeCoeff * y ≤ (601 / 1000 : ℝ))
    (h5 : smallCoeff * (-x) + largeCoeff * y ≤ (619 / 1000 : ℝ))
    (h6 : diagonalCoeff * (-x) + diagonalCoeff * y ≤ (640 / 1000 : ℝ))
    (h8 : -x ≤ (677 / 1000 : ℝ)) :
    x ^ 2 + y ^ 2 ≤ (stripSquare i : ℝ) := by
  have hxrad : |x| ≤ (radius : ℝ) := by
    apply (sq_le_sq₀ (abs_nonneg x) (by norm_num)).1
    rw [sq_abs]
    linarith only [hrad, sq_nonneg y]
  have project (a b threshold : ℚ) {z : ℝ}
      (ha : 0 < (a : ℝ)) (hb : 0 ≤ (b : ℝ))
      (hp : (a : ℝ) * z + (b : ℝ) * y ≤ (threshold : ℝ)) :
      z ≤ (projectionEnvelope i a b threshold : ℝ) :=
    le_projectionEnvelope hlo ha hb hp
  have hx : |x| ≤ (max (positiveEnvelope i) (negativeEnvelope i) : ℚ) := by
    rw [Rat.cast_max]
    by_cases hx : 0 ≤ x
    · apply le_max_of_le_left
      rw [abs_of_nonneg hx] at hxrad ⊢
      simp only [positiveEnvelope, Rat.cast_min, le_min_iff]
      refine ⟨by simpa using hxrad, ?_, ?_, ?_⟩
      · exact project largeCoeff smallCoeff (757 / 1000) (by norm_num) (by norm_num)
          (by simpa using h1)
      · exact project diagonalCoeff diagonalCoeff (663 / 1000) (by norm_num) (by norm_num)
          (by simpa using h2)
      · exact project smallCoeff largeCoeff (601 / 1000) (by norm_num) (by norm_num)
          (by simpa using h3)
    · apply le_max_of_le_right
      rw [abs_of_nonpos (le_of_not_ge hx)] at hxrad ⊢
      simp only [negativeEnvelope, Rat.cast_min, le_min_iff]
      refine ⟨by simpa using hxrad, ?_, ?_, by simpa using h8⟩
      · exact project smallCoeff largeCoeff (619 / 1000) (by norm_num) (by norm_num)
          (by simpa using h5)
      · exact project diagonalCoeff diagonalCoeff (640 / 1000) (by norm_num) (by norm_num)
          (by simpa using h6)
  simp only [stripSquare, Rat.cast_min, Rat.cast_add, Rat.cast_pow, le_min_iff]
  refine ⟨by simpa using hrad, ?_⟩
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hx2
  exact add_le_add hx2 (pow_le_pow_left₀ hy hhi 2)

private theorem small_square_bound {u y : ℝ} (hu : 0 ≤ u) (hyu : y ^ 2 ≤ u)
    (huc : u ≤ correction) :
    u ^ 3 * ((u - correction) ^ 2 + 4 * correction * y ^ 2) < limit ^ 2 := by
  have hc : 0 ≤ (correction : ℝ) := by norm_num
  have hinner : (u - correction) ^ 2 + 4 * correction * y ^ 2 ≤ 4 * correction ^ 2 := by
    have hsum : (u + correction) ^ 2 ≤ (2 * correction) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hu hc) (by linarith) 2
    have hterm := mul_le_mul_of_nonneg_left hyu (show 0 ≤ (4 * correction : ℝ) by norm_num)
    nlinarith only [hsum, hterm]
  calc
    _ ≤ correction ^ 3 * (4 * correction ^ 2) := mul_le_mul
      (pow_le_pow_left₀ hu huc 3) hinner
      (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
      (pow_nonneg hc 3)
    _ < _ := by norm_num

/-- The squared seven-power polynomial bound using the rational projection
constraints. Here `y` is nonnegative (in the application, `|Im w|`). -/
theorem region_polynomial_sq_bound_rational {x y : ℝ}
    (hy : 0 ≤ y) (hymax : y ≤ (583 / 1000 : ℝ))
    (hrad : x ^ 2 + y ^ 2 ≤ (radius : ℝ) ^ 2)
    (h1 : largeCoeff * x + smallCoeff * y ≤ (757 / 1000 : ℝ))
    (h2 : diagonalCoeff * x + diagonalCoeff * y ≤ (663 / 1000 : ℝ))
    (h3 : smallCoeff * x + largeCoeff * y ≤ (601 / 1000 : ℝ))
    (h5 : smallCoeff * (-x) + largeCoeff * y ≤ (619 / 1000 : ℝ))
    (h6 : diagonalCoeff * (-x) + diagonalCoeff * y ≤ (640 / 1000 : ℝ))
    (h8 : -x ≤ (677 / 1000 : ℝ)) :
    (x ^ 2 + y ^ 2) ^ 3 * (((x ^ 2 + y ^ 2) - correction) ^ 2 +
      4 * correction * y ^ 2) < limit ^ 2 := by
  let u := x ^ 2 + y ^ 2
  change u ^ 3 * ((u - correction) ^ 2 + 4 * correction * y ^ 2) < limit ^ 2
  have hu : 0 ≤ u := add_nonneg (sq_nonneg x) (sq_nonneg y)
  by_cases huc : u ≤ correction
  · exact small_square_bound hu (le_add_of_nonneg_left (sq_nonneg x)) huc
  have hloU : (correction : ℝ) ≤ u := le_of_not_ge huc
  obtain ⟨i, hi, hlo, hhi⟩ := strip_cover hy (n := 583) (by simpa using hymax) (by decide)
  have hhi' : y ≤ (stripUpper i : ℝ) := by simpa [stripUpper] using hhi
  have hU : u ≤ (stripSquare i : ℝ) :=
    square_le_strip hy (by simpa [stripLower] using hlo) hhi' hrad h1 h2 h3 h5 h6 h8
  have hpass : stripPasses i = true :=
    List.all_eq_true.mp stripTable i (List.mem_range.mpr hi)
  simp only [stripPasses, decide_eq_true_eq] at hpass
  rcases hpass with hw | hw
  · have hw' : (stripSquare i : ℝ) < correction := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 hw
    exact False.elim ((hloU.trans hU).not_gt hw')
  · have hw' : (stripSquare i : ℝ) ^ 3 *
        (((stripSquare i : ℝ) - correction) ^ 2 + 4 * correction * (stripUpper i : ℝ) ^ 2)
          < limit ^ 2 := by
      simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 hw
    apply lt_of_le_of_lt _ hw'
    refine mul_le_mul (pow_le_pow_left₀ hu hU 3) ?_ ?_ (pow_nonneg (hu.trans hU) 3)
    · exact add_le_add
        (pow_le_pow_left₀ (sub_nonneg.mpr hloU) (sub_le_sub_right hU _) 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hhi' 2) (by norm_num))
    · exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem projection_coefficients :
    (largeCoeff : ℝ) ≤ Real.cos (Real.pi / 8) ∧
    (smallCoeff : ℝ) ≤ Real.sin (Real.pi / 8) ∧
    (diagonalCoeff : ℝ) ≤ Real.cos (Real.pi / 4) := by
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hrootlo : (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [hroot]
    norm_num
  have hroothi : Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [hroot]
    norm_num
  have hcos : (2 * largeCoeff : ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by linarith only [hrootlo])]
    linarith only [hrootlo]
  have hsin : (2 * smallCoeff : ℝ) ≤ Real.sqrt (2 - Real.sqrt 2) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by linarith only [hroothi])]
    linarith only [hroothi]
  rw [Real.cos_pi_div_eight, Real.sin_pi_div_eight, Real.cos_pi_div_four]
  exact ⟨by linarith only [hcos], by linarith only [hsin], by linarith only [hrootlo]⟩

private theorem weaken_projection {x y a b A B t : ℝ}
    (hy : 0 ≤ y) (hymax : y ≤ (583 / 1000 : ℝ))
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : (583 / 1000 : ℝ) ≤ t)
    (haA : a ≤ A) (hbB : b ≤ B) (h : A * x + B * y ≤ t) :
    a * x + b * y ≤ t := by
  by_cases hx : 0 ≤ x
  · exact (add_le_add (mul_le_mul_of_nonneg_right haA hx)
      (mul_le_mul_of_nonneg_right hbB hy)).trans h
  · have hbx : b * y ≤ y := by simpa using mul_le_mul_of_nonneg_right hb hy
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hx), hbx, hymax, ht]

/-- The projection thresholds in §6, indexed by the direction in units of `π/8`.
Only `1, 2, 3, 4, 5, 6, 8` are used. -/
noncomputable def regionProjectionThreshold : ℕ → ℝ
  | 1 => 757 / 1000
  | 2 => 663 / 1000
  | 3 => 601 / 1000
  | 4 => 583 / 1000
  | 5 => 619 / 1000
  | 6 => 640 / 1000
  | 8 => 677 / 1000
  | _ => 0

/-- The squared seven-power polynomial bound on the §7 region. The two
projection inequalities at each `j` are the projections at `±jπ/8`. -/
theorem region_polynomial_sq_bound {x z : ℝ}
    (hrad : x ^ 2 + z ^ 2 ≤ (radius : ℝ) ^ 2)
    (hproj : ∀ j ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ),
      x * Real.cos (j * Real.pi / 8) + z * Real.sin (j * Real.pi / 8) ≤
          regionProjectionThreshold j ∧
      x * Real.cos (j * Real.pi / 8) - z * Real.sin (j * Real.pi / 8) ≤
          regionProjectionThreshold j) :
    (x ^ 2 + z ^ 2) ^ 3 * (((x ^ 2 + z ^ 2) - correction) ^ 2 +
      4 * correction * z ^ 2) < limit ^ 2 := by
  let y := |z|
  have hy : 0 ≤ y := abs_nonneg z
  have hp (j : ℕ) (hj : j ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ)) :
      Real.cos (j * Real.pi / 8) * x + Real.sin (j * Real.pi / 8) * y ≤
        regionProjectionThreshold j := by
    by_cases hz : 0 ≤ z
    · simpa [y, abs_of_nonneg hz, mul_comm] using (hproj j hj).1
    · simpa [y, abs_of_nonpos (le_of_not_ge hz), sub_eq_add_neg, mul_comm]
        using (hproj j hj).2
  have angle2 : (2 : ℝ) * Real.pi / 8 = Real.pi / 4 := by ring
  have angle3 : (3 : ℝ) * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
  have angle4 : (4 : ℝ) * Real.pi / 8 = Real.pi / 2 := by ring
  have angle5 : (5 : ℝ) * Real.pi / 8 = Real.pi - (Real.pi / 2 - Real.pi / 8) := by ring
  have angle6 : (6 : ℝ) * Real.pi / 8 = Real.pi - Real.pi / 4 := by ring
  have angle8 : (8 : ℝ) * Real.pi / 8 = Real.pi := by ring
  have hymax : y ≤ (583 / 1000 : ℝ) := by
    simpa [angle4, regionProjectionThreshold] using hp 4 (by simp)
  obtain ⟨hcos, hsin, hdiag⟩ := projection_coefficients
  have weaken {X a b A B t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (ht : (583 / 1000 : ℝ) ≤ t)
      (haA : a ≤ A) (hbB : b ≤ B) (h : A * X + B * y ≤ t) :
      a * X + b * y ≤ t := weaken_projection hy hymax ha hb ht haA hbB h
  have h1 : largeCoeff * x + smallCoeff * y ≤ (757 / 1000 : ℝ) :=
    weaken (by norm_num) (by norm_num) (by norm_num) hcos hsin
      (by simpa [regionProjectionThreshold] using hp 1 (by simp))
  have h2 : diagonalCoeff * x + diagonalCoeff * y ≤ (663 / 1000 : ℝ) :=
    weaken (by norm_num) (by norm_num) (by norm_num) hdiag hdiag
      (by simpa [angle2, Real.sin_pi_div_four, Real.cos_pi_div_four,
        regionProjectionThreshold] using hp 2 (by simp))
  have h3 : smallCoeff * x + largeCoeff * y ≤ (601 / 1000 : ℝ) :=
    weaken (by norm_num) (by norm_num) (by norm_num) hsin hcos
      (by simpa [angle3, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        regionProjectionThreshold] using hp 3 (by simp))
  have h5 : smallCoeff * (-x) + largeCoeff * y ≤ (619 / 1000 : ℝ) :=
    weaken (by norm_num) (by norm_num) (by norm_num) hsin hcos
      (by simpa [angle5, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub, regionProjectionThreshold] using hp 5 (by simp))
  have h6 : diagonalCoeff * (-x) + diagonalCoeff * y ≤ (640 / 1000 : ℝ) :=
    weaken (by norm_num) (by norm_num) (by norm_num) hdiag hdiag
      (by simpa [angle6, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_four,
        Real.cos_pi_div_four, regionProjectionThreshold] using hp 6 (by simp))
  have h8 : -x ≤ (677 / 1000 : ℝ) := by
    simpa [angle8, regionProjectionThreshold] using hp 8 (by simp)
  simpa [y, sq_abs] using
    region_polynomial_sq_bound_rational hy hymax (by simpa [y, sq_abs] using hrad)
      h1 h2 h3 h5 h6 h8

end GaussianLinnik
