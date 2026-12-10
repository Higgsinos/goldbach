import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact numerical certificates for the six- and seven-power deviation rates.
The finite block-moment bounds are inputs to the rate theorems. -/

open scoped BigOperators

namespace GaussianLinnik.MomentConstants

/-- Fixed-point Taylor terms, rounding each term down before computing the next. -/
def expLowerTerm (scale numerator denominator : ℕ) : ℕ → ℕ
  | 0 => scale
  | k + 1 => expLowerTerm scale numerator denominator k * numerator /
      (denominator * (k + 1))

def expLowerSum (scale numerator denominator : ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, expLowerTerm scale numerator denominator k

private theorem expLowerTerm_le (scale numerator : ℕ) {denominator : ℕ}
    (hd : 0 < denominator) (k : ℕ) :
    (expLowerTerm scale numerator denominator k : ℝ) ≤
      scale * ((numerator : ℝ) / denominator) ^ k / k.factorial := by
  induction k with
  | zero => simp [expLowerTerm]
  | succ k ih =>
    have hd' : 0 < (denominator : ℝ) := by exact_mod_cast hd
    have hdiv : 0 < (denominator : ℝ) * ((k : ℝ) + 1) := by positivity
    have hround : ((expLowerTerm scale numerator denominator (k + 1) : ℕ) : ℝ) *
        ((denominator : ℝ) * ((k : ℝ) + 1)) ≤
        (expLowerTerm scale numerator denominator k : ℝ) * numerator := by
      exact_mod_cast Nat.div_mul_le_self (expLowerTerm scale numerator denominator k * numerator)
        (denominator * (k + 1))
    calc
      _ ≤ (expLowerTerm scale numerator denominator k : ℝ) * numerator /
          ((denominator : ℝ) * ((k : ℝ) + 1)) := (le_div_iff₀ hdiv).2 hround
      _ ≤ (scale * ((numerator : ℝ) / denominator) ^ k / k.factorial) * numerator /
          ((denominator : ℝ) * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity)) hdiv.le
      _ = _ := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk : 0 < (k : ℝ) + 1 := by positivity
        field_simp

/-- Soundness of the integer Taylor-sum certificate for a strict logarithm bound. -/
theorem log_lt_of_expLowerSum {scale numerator denominator value n : ℕ}
    (hs : 0 < scale) (hd : 0 < denominator) (hv : 0 < value)
    (h : scale * value < expLowerSum scale numerator denominator n) :
    Real.log (value : ℝ) < (numerator : ℝ) / denominator := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hv' : 0 < (value : ℝ) := by exact_mod_cast hv
  apply (Real.log_lt_iff_lt_exp hv').2
  apply lt_of_mul_lt_mul_left _ hs'.le
  calc
    (scale : ℝ) * value < (expLowerSum scale numerator denominator n : ℝ) := by
      exact_mod_cast h
    _ ≤ ∑ k ∈ Finset.range n, (scale : ℝ) * ((numerator : ℝ) / denominator) ^ k /
        k.factorial := by
      simp only [expLowerSum, Nat.cast_sum]
      exact Finset.sum_le_sum fun k _ => expLowerTerm_le scale numerator hd k
    _ = (scale : ℝ) * ∑ k ∈ Finset.range n, ((numerator : ℝ) / denominator) ^ k /
        k.factorial := by simp only [Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) n) hs'.le

private theorem logCertificate {numerator denominator value : ℕ}
    (hd : 0 < denominator) (hv : 0 < value)
    (h : 10 ^ 30 * value < expLowerSum (10 ^ 30) numerator denominator 61) :
    Real.log (value : ℝ) < (numerator : ℝ) / denominator :=
  log_lt_of_expLowerSum (by decide) hd hv h

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem log_two_lt : Real.log 2 < (6932 : ℝ) / 10000 :=
  logCertificate (by decide) (by decide) (by decide)

theorem log_213_lt : Real.log 213 < (5362 : ℝ) / 1000 :=
  logCertificate (by decide) (by decide) (by decide)

theorem log_2010_lt : Real.log 2010 < (7606 : ℝ) / 1000 :=
  logCertificate (by decide) (by decide) (by decide)

/-- The direction index gives the angle in units of `π/8`. -/
inductive Direction
  | one | two | three | four | five | six | eight

structure GridRow where
  index : ℕ
  thresholdMillis : ℕ
  tNumerator : ℕ
  tDenominator : ℕ
  bound : ℕ
  logCeilingMillis : ℕ

noncomputable def GridRow.threshold (r : GridRow) : ℝ := (r.thresholdMillis : ℝ) / 1000

noncomputable def GridRow.t (r : GridRow) : ℝ := (r.tNumerator : ℝ) / r.tDenominator

def gridRow : Direction → GridRow
  | .one   => ⟨1, 757, 11, 10,   62, 4128⟩
  | .two   => ⟨2, 663,  8,  5,  601, 6399⟩
  | .three => ⟨3, 601,  2,  1, 2475, 7814⟩
  | .four  => ⟨4, 583, 23, 10, 9750, 9186⟩
  | .five  => ⟨5, 619,  2,  1, 3490, 8158⟩
  | .six   => ⟨6, 640,  9,  5, 1510, 7320⟩
  | .eight => ⟨8, 677,  7,  5,  195, 5273⟩

theorem grid_log_lt (j : Direction) :
    Real.log (gridRow j).bound < ((gridRow j).logCeilingMillis : ℝ) / 1000 := by
  cases j <;> exact logCertificate (by decide) (by decide) (by decide)

theorem grid_t_pos (j : Direction) : 0 < (gridRow j).t := by
  cases j <;> norm_num [GridRow.t, gridRow]

theorem pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d2,
    mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]

/-- The six-power block bound gives a rate strictly greater than `(log 2)/2`. -/
theorem six_rate {B : ℝ} (hB : 0 < B) (hbound : B ≤ 213) :
    Real.log 2 / 2 < (22 / 25 : ℝ) * (6995 / 10000) - Real.log B / 20 := by
  linarith [log_two_lt, log_213_lt, Real.log_le_log hB hbound]

/-- When converting from `L` to `log X / log 2`, the six-power rate allows
an additional `1/1000` in the exponent of `X`. -/
theorem six_rate_with_slack {B : ℝ} (hB : 0 < B) (hbound : B ≤ 213) :
    (1 / 2 + 1 / 1000 : ℝ) * Real.log 2 <
      (22 / 25 : ℝ) * (6995 / 10000) - Real.log B / 20 := by
  linarith [log_two_lt, log_213_lt, Real.log_le_log hB hbound]

/-- The seven-power radial block bound gives a rate strictly greater than `0.418`. -/
theorem seven_radial_rate {B : ℝ} (hB : 0 < B) (hbound : B ≤ 2010) :
    (418 / 1000 : ℝ) < (19 / 20 : ℝ) * (7739 / 10000) - Real.log B / 24 := by
  linarith [log_2010_lt, Real.log_le_log hB hbound]

theorem seven_rate_margin :
    (1 - 199 / 500 : ℝ) * Real.log 2 < (418 / 1000 : ℝ) := by
  linarith [log_two_lt]

/-- All seven-power rates above `0.418` likewise allow an additional
`1/1000` in the exponent of `X`. -/
theorem seven_rate_margin_with_slack :
    (1 - 199 / 500 + 1 / 1000 : ℝ) * Real.log 2 < (418 / 1000 : ℝ) := by
  linarith [log_two_lt]

/-- The `32 × 32` grid interpolation loss follows from the squared-distance bound. -/
theorem grid_interpolation_loss {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ^ 2 ≤ 1 / (2 * (32 : ℝ) ^ 2)) :
    4 * Real.pi ^ 2 * t * s ^ 2 / 2 ≤ Real.pi ^ 2 * t / 32 ^ 2 := by
  calc
    _ ≤ 4 * Real.pi ^ 2 * t * (1 / (2 * (32 : ℝ) ^ 2)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
    _ = _ := by ring

/-- A lift of a `32 × 32` torus grid point is within the squared-distance
bound used by the continuum interpolation. -/
theorem exists_endpoint_grid_point (x y : ℝ) :
    ∃ a b : ℤ, (x - a / (32 : ℝ)) ^ 2 + (y - b / (32 : ℝ)) ^ 2 ≤
      1 / (2 * (32 : ℝ) ^ 2) := by
  have coord (z : ℝ) : (z - ↑(round (32 * z)) / 32) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    have h := abs_sub_round (32 * z)
    have habs : |z - ↑(round (32 * z)) / 32| ≤ (1 / 64 : ℝ) := by
      rw [show z - ↑(round (32 * z)) / 32 = (32 * z - ↑(round (32 * z))) / 32 by ring,
        abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
      linarith
    rw [← sq_abs (z - ↑(round (32 * z)) / 32)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact ⟨round (32 * x), round (32 * y), by linarith [coord x, coord y]⟩

/-- Each tabulated grid bound gives a seven-power rate above `0.418`, including
the continuum loss in the logarithm of the ten-step moment. -/
theorem seven_grid_rate (j : Direction) {B grid : ℝ}
    (hgrid : 0 < grid) (hbound : grid ≤ (gridRow j).bound)
    (hinterp : Real.log B ≤ Real.log grid + Real.pi ^ 2 * (gridRow j).t / 32 ^ 2) :
    (418 / 1000 : ℝ) < (gridRow j).t * (gridRow j).threshold - Real.log B / 10 := by
  have hlog := (Real.log_le_log hgrid hbound).trans_lt (grid_log_lt j)
  have hpi : Real.pi ^ 2 * (gridRow j).t < 10 * (gridRow j).t :=
    mul_lt_mul_of_pos_right pi_sq_lt_ten (grid_t_pos j)
  cases j <;> norm_num [GridRow.t, GridRow.threshold, gridRow] at * <;> linarith

private theorem projection_cos_lower {θ : ℝ} (hθ : |θ| ≤ Real.pi / 256) :
    1 - (10 : ℝ) / (2 * 256 ^ 2) < Real.cos θ := by
  have hsq : θ ^ 2 ≤ (Real.pi / 256) ^ 2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
  rw [div_pow] at hsq
  norm_num at hsq
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ), pi_sq_lt_ten]

theorem six_projection_threshold {r θ : ℝ} (hr : (7 / 10 : ℝ) < r)
    (hθ : |θ| ≤ Real.pi / 256) : (6995 / 10000 : ℝ) < r * Real.cos θ := by
  have hcos := projection_cos_lower hθ
  have hpos : 0 < Real.cos θ := by linarith
  linarith [mul_lt_mul_of_pos_right hr hpos]

theorem seven_projection_threshold {r θ : ℝ} (hr : (774 / 1000 : ℝ) < r)
    (hθ : |θ| ≤ Real.pi / 256) : (7739 / 10000 : ℝ) < r * Real.cos θ := by
  have hcos := projection_cos_lower hθ
  have hpos : 0 < Real.cos θ := by linarith
  linarith [mul_lt_mul_of_pos_right hr hpos]

/-- Round an angle to one of the 256 equally spaced directions. We keep an
integer representative of the angular error to make its small size explicit. -/
private theorem exists_projection_direction (w : ℂ) :
    ∃ j : Fin 256, ∃ θ : ℝ, |θ| ≤ Real.pi / 256 ∧
      w.re * Real.cos (j.val * (2 * Real.pi / 256)) +
        w.im * Real.sin (j.val * (2 * Real.pi / 256)) = ‖w‖ * Real.cos θ := by
  let step : ℝ := 2 * Real.pi / 256
  have hstep : 0 < step := by dsimp [step]; positivity [Real.pi_pos]
  let k := round (w.arg / step)
  let j := k % 256
  have hj0 : 0 ≤ j := Int.emod_nonneg _ (by decide)
  have hj1 : j < 256 := Int.emod_lt_of_pos _ (by decide)
  have hj : j.toNat < 256 := (Int.toNat_lt hj0).2 hj1
  have hjcast : (j.toNat : ℝ) = (j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hj0
  refine ⟨⟨j.toNat, hj⟩, w.arg - k * step, ?_, ?_⟩
  · have herr := abs_sub_round (w.arg / step)
    change |w.arg / step - (k : ℝ)| ≤ 1 / 2 at herr
    calc
      _ = |(w.arg / step - (k : ℝ)) * step| := by
        rw [sub_mul, div_mul_cancel₀ _ hstep.ne']
      _ = |w.arg / step - (k : ℝ)| * step := by rw [abs_mul, abs_of_nonneg hstep.le]
      _ ≤ (1 / 2 : ℝ) * step := mul_le_mul_of_nonneg_right herr hstep.le
      _ = _ := by dsimp [step]; ring
  · have hk : (j : ℝ) + 256 * (↑(k / 256) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.emod_add_mul_ediv k 256
    change w.re * Real.cos ((j.toNat : ℝ) * step) +
      w.im * Real.sin ((j.toNat : ℝ) * step) = _
    rw [hjcast, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, mul_assoc, mul_assoc,
      ← mul_add, ← Real.cos_sub]
    have heq : w.arg - (k : ℝ) * step =
        (w.arg - (j : ℝ) * step) - (↑(k / 256) : ℝ) * (2 * Real.pi) := by
      rw [← hk]
      dsimp [step]
      ring
    rw [heq, Real.cos_sub_int_mul_two_pi]

theorem exists_six_projection (w : ℂ) (hw : (7 / 10 : ℝ) < ‖w‖) :
    ∃ j : Fin 256, (6995 / 10000 : ℝ) <
      w.re * Real.cos (j.val * (2 * Real.pi / 256)) +
        w.im * Real.sin (j.val * (2 * Real.pi / 256)) := by
  obtain ⟨j, θ, hθ, hj⟩ := exists_projection_direction w
  exact ⟨j, by rw [hj]; exact six_projection_threshold hw hθ⟩

theorem exists_seven_projection (w : ℂ) (hw : (774 / 1000 : ℝ) < ‖w‖) :
    ∃ j : Fin 256, (7739 / 10000 : ℝ) <
      w.re * Real.cos (j.val * (2 * Real.pi / 256)) +
        w.im * Real.sin (j.val * (2 * Real.pi / 256)) := by
  obtain ⟨j, θ, hθ, hj⟩ := exists_projection_direction w
  exact ⟨j, by rw [hj]; exact seven_projection_threshold hw hθ⟩

/-- The smallest natural number whose square is at least `n`. -/
def ceilingSqrt (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1

private theorem le_ceilingSqrt_sq (n : ℕ) : n ≤ ceilingSqrt n ^ 2 := by
  unfold ceilingSqrt
  split
  · omega
  · exact (Nat.lt_succ_sqrt' n).le

/-- Soundness of the first-quadrant half-angle step in the dyadic cosine
table. The two integer radicands are respectively rounded down and up. -/
theorem dyadic_cosine_half_angle {scale : ℕ} {lower upper : ℤ} {x : ℝ}
    (hs : 0 < scale) (hl' : 0 ≤ (scale : ℤ) + lower)
    (hu' : 0 ≤ (scale : ℤ) + upper)
    (hx₁ : -Real.pi ≤ x) (hx₂ : x ≤ Real.pi)
    (hl : (lower : ℝ) / scale ≤ Real.cos x) (hu : Real.cos x ≤ (upper : ℝ) / scale) :
    (Nat.sqrt (((scale + lower).toNat * scale) / 2) : ℝ) / scale ≤ Real.cos (x / 2) ∧
      Real.cos (x / 2) ≤ (ceilingSqrt (((scale + upper).toNat * scale) ⌈/⌉ 2) : ℝ) / scale := by
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hlcast : ((scale + lower).toNat : ℝ) = scale + (lower : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hl'
  have hucast : ((scale + upper).toNat : ℝ) = scale + (upper : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hu'
  have hc : 0 ≤ (1 + Real.cos x) / 2 := by linarith [Real.neg_one_le_cos x]
  rw [Real.cos_half hx₁ hx₂]
  constructor
  · apply Real.le_sqrt_of_sq_le
    let n := (scale + lower).toNat * scale
    have hNat : (n / 2).sqrt ^ 2 * 2 ≤ n :=
      (Nat.mul_le_mul_right 2 (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
    have hR : ((n / 2).sqrt : ℝ) ^ 2 * 2 ≤ ((scale : ℝ) + lower) * scale := by
      rw [← hlcast]
      exact_mod_cast hNat
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hscaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsR).mp hl) hsR.le
    nlinarith
  · apply (Real.sqrt_le_left (by positivity)).2
    let n := (scale + upper).toNat * scale
    have hNat : n ≤ 2 * ceilingSqrt (n ⌈/⌉ 2) ^ 2 :=
      (le_smul_ceilDiv (α := ℕ) (b := n) (by decide : 0 < 2)).trans
        (Nat.mul_le_mul_left 2 (le_ceilingSqrt_sq _))
    have hR : ((scale : ℝ) + upper) * scale ≤ 2 * (ceilingSqrt (n ⌈/⌉ 2) : ℝ) ^ 2 := by
      rw [← hucast]
      exact_mod_cast hNat
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hscaled := mul_le_mul_of_nonneg_right ((le_div_iff₀ hsR).mp hu) hsR.le
    nlinarith

/-- Fixed-point scale used by the outward-rounded exponential table. -/
def expScale : ℕ := 10 ^ 30

private def expStepDenominator (k : ℕ) : ℕ := 1000 ^ k * k.factorial

private def expStepLower : ℕ :=
  ∑ k ∈ Finset.range 9, expScale / expStepDenominator k

private def expStepUpper : ℕ :=
  (∑ k ∈ Finset.range 9, expScale ⌈/⌉ expStepDenominator k) +
    ((2 * expScale) ⌈/⌉ expStepDenominator 9)

private theorem expStepLower_le :
    (expStepLower : ℝ) / expScale ≤ Real.exp (1 / 1000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 / 1000 : ℝ)) (by norm_num) 9
  have hval : expStepLower = 1001000500166708341668055753989 := by decide
  rw [hval]
  refine le_trans ?_ h
  norm_num [expScale, Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_le_expStepUpper :
    Real.exp (1 / 1000 : ℝ) ≤ (expStepUpper : ℝ) / expScale := by
  have h := Real.exp_bound' (x := (1 / 1000 : ℝ)) (by norm_num) (by norm_num)
    (n := 9) (by decide)
  have hval : expStepUpper = 1001000500166708341668055753996 := by decide
  rw [hval]
  refine h.trans ?_
  norm_num [expScale, Finset.sum_range_succ, Nat.factorial_succ]

private theorem cast_floor_le {n d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self n d

private theorem cast_le_ceil {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ ((n ⌈/⌉ d : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  rw [mul_comm]
  exact_mod_cast (le_smul_ceilDiv (b := n) hd)

private def expPositiveLower : ℕ → ℕ
  | 0 => expScale
  | k + 1 => expPositiveLower k * expStepLower / expScale

/-- Outward-rounded upper table for positive steps of size `1/1000`. -/
def expPositiveUpper : ℕ → ℕ
  | 0 => expScale
  | k + 1 => (expPositiveUpper k * expStepUpper) ⌈/⌉ expScale

/-- Outward-rounded upper table for negative steps of size `1/1000`. -/
def expNegativeUpper (k : ℕ) : ℕ := (expScale * expScale) ⌈/⌉ expPositiveLower k

private theorem expPositiveLower_le (k : ℕ) :
    (expPositiveLower k : ℝ) / expScale ≤ Real.exp ((k : ℝ) / 1000) := by
  have hs : 0 < (expScale : ℝ) := by norm_num [expScale]
  induction k with
  | zero => simp [expPositiveLower, hs.ne']
  | succ k ih =>
    rw [Nat.cast_succ, add_div, Real.exp_add]
    calc
      _ ≤ ((expPositiveLower k : ℝ) * expStepLower / expScale) / expScale :=
        div_le_div_of_nonneg_right
          (by simpa [expPositiveLower, Nat.cast_mul] using
            (cast_floor_le (n := expPositiveLower k * expStepLower) (d := expScale) (by decide)))
          hs.le
      _ = ((expPositiveLower k : ℝ) / expScale) * ((expStepLower : ℝ) / expScale) := by ring
      _ ≤ _ := mul_le_mul ih expStepLower_le (by positivity) (Real.exp_nonneg _)

theorem exp_le_expPositiveUpper (k : ℕ) :
    Real.exp ((k : ℝ) / 1000) ≤ (expPositiveUpper k : ℝ) / expScale := by
  have hs : 0 < (expScale : ℝ) := by norm_num [expScale]
  induction k with
  | zero => simp [expPositiveUpper, hs.ne']
  | succ k ih =>
    rw [Nat.cast_succ, add_div, Real.exp_add]
    calc
      _ ≤ ((expPositiveUpper k : ℝ) / expScale) * ((expStepUpper : ℝ) / expScale) :=
        mul_le_mul ih exp_le_expStepUpper (Real.exp_nonneg _) (by positivity)
      _ = ((expPositiveUpper k : ℝ) * expStepUpper / expScale) / expScale := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by simpa [expPositiveUpper, Nat.cast_mul] using
          (cast_le_ceil (n := expPositiveUpper k * expStepUpper) (d := expScale) (by decide)))
        hs.le

private theorem expPositiveLower_ge_scale (k : ℕ) : expScale ≤ expPositiveLower k := by
  have hstep : expScale ≤ expStepLower := by decide
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply (Nat.le_div_iff_mul_le (by decide : 0 < expScale)).2
    exact Nat.mul_le_mul ih hstep

theorem exp_le_expNegativeUpper (k : ℕ) :
    Real.exp (-((k : ℝ) / 1000)) ≤ (expNegativeUpper k : ℝ) / expScale := by
  have hs : 0 < expScale := by decide
  have hl : 0 < expPositiveLower k := hs.trans_le (expPositiveLower_ge_scale k)
  have hsR : 0 < (expScale : ℝ) := by exact_mod_cast hs
  have hlR : 0 < (expPositiveLower k : ℝ) := by exact_mod_cast hl
  rw [Real.exp_neg, ← one_div]
  calc
    _ ≤ 1 / ((expPositiveLower k : ℝ) / expScale) :=
      one_div_le_one_div_of_le (div_pos hlR hsR) (expPositiveLower_le k)
    _ = ((expScale : ℝ) * expScale / expPositiveLower k) / expScale := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (by simpa [expNegativeUpper, Nat.cast_mul] using
        (cast_le_ceil (n := expScale * expScale) hl))
      hsR.le

/-- Table entry for an integer exponent bin, in units of `1/1000`. -/
def expUpperBin : ℤ → ℕ
  | .ofNat k => expPositiveUpper k
  | .negSucc k => expNegativeUpper (k + 1)

theorem exp_le_expUpperBin {x : ℝ} (bin : ℤ) (h : x ≤ (bin : ℝ) / 1000) :
    Real.exp x ≤ (expUpperBin bin : ℝ) / expScale := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  cases bin with
  | ofNat k => simpa [expUpperBin] using exp_le_expPositiveUpper k
  | negSucc k =>
    have hcast : (Int.negSucc k : ℝ) = -((k + 1 : ℕ) : ℝ) := by
      simp [Int.cast_negSucc, add_comm]
    rw [hcast, neg_div]
    exact exp_le_expNegativeUpper (k + 1)

/-- A strict integer comparison for the sum of rounded entries yields a
strict real bound on the normalized exponential moment of that fiber. -/
theorem finite_moment_lt_of_rounded_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (exponent : ι → ℝ) (bin : ι → ℤ) (bound : ℕ)
    (hbin : ∀ i, exponent i ≤ (bin i : ℝ) / 1000)
    (hcert : ∑ i, expUpperBin (bin i) < bound * Fintype.card ι * expScale) :
    (∑ i, Real.exp (exponent i)) / Fintype.card ι < (bound : ℝ) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hs : 0 < (expScale : ℝ) := by norm_num [expScale]
  apply (div_lt_iff₀ hcard).2
  calc
    _ ≤ ∑ i, (expUpperBin (bin i) : ℝ) / expScale :=
      Finset.sum_le_sum fun i _ => exp_le_expUpperBin (bin i) (hbin i)
    _ = (∑ i, (expUpperBin (bin i) : ℝ)) / expScale := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ < _ := by
      apply (div_lt_iff₀ hs).2
      exact_mod_cast hcert

end GaussianLinnik.MomentConstants
