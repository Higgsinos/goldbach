import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite layer bounds and uniform transfer tails

Layer masses and the anchor vector are quantitative inputs. The finite sum
and the propagation beyond the anchor are proved here.
-/

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Linnik

/-- The radial exceptional integrand for power `j + 2` is increasing for
nonnegative radii. Factoring out the square also identifies its zero region. -/
theorem radial_positive_part_mono (j : ℕ) (h : ℝ) :
    MonotoneOn (fun r : ℝ => max (r ^ (j + 2) - h * r ^ 2) 0) (Set.Ici 0) := by
  intro a ha b hb hab
  have factor (r : ℝ) :
      max (r ^ (j + 2) - h * r ^ 2) 0 = r ^ 2 * max (r ^ j - h) 0 := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero, pow_add]
    ring_nf
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change max (a ^ (j + 2) - h * a ^ 2) 0 ≤ max (b ^ (j + 2) - h * b ^ 2) 0
  rw [factor a, factor b]
  exact mul_le_mul (pow_le_pow_left₀ ha hab _) (max_le_max
    (sub_le_sub_right (pow_le_pow_left₀ ha hab _) h) le_rfl)
    (le_max_right _ _) (sq_nonneg _)

/-- The corresponding polynomial envelope for (37), where the polygon
provides separate upper bounds for `|z|²` and `|Q_d(z)|`. -/
theorem product_positive_part_le {r q radius quotient h : ℝ}
    (hr : 0 ≤ r) (hradius : r ≤ radius) (hquotient : q ≤ quotient) :
    max (r * q - h * r) 0 ≤ radius * max (quotient - h) 0 := by
  calc
    _ = r * max (q - h) 0 := by rw [mul_max_of_nonneg _ _ hr, mul_zero]; ring_nf
    _ ≤ _ := mul_le_mul hradius (max_le_max (sub_le_sub_right hquotient h) le_rfl)
      (le_max_right _ _) (hr.trans hradius)

section Layers

variable {α : Type*}

/-- Pointwise finite layer-cake bound. Outside `failure i` the value is at
most `height i`. The estimate does not require exact level sets. -/
theorem finite_layers_pointwise
    (f : α → ℝ) (height : ℕ → ℝ) (failure : ℕ → Set α)
    (hstep : Monotone height)
    (hcap : ∀ i x, x ∉ failure i → f x ≤ height i) (n : ℕ) (x : α) :
    min (f x) (height n) ≤ height 0 + ∑ i ∈ Finset.range n,
      (failure i).indicator (fun _ => height (i + 1) - height i) x := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases hx : x ∈ failure n
    · rw [Set.indicator_of_mem hx]
      have hinc : 0 ≤ height (n + 1) - height n :=
        sub_nonneg.mpr (hstep (Nat.le_succ n))
      apply le_trans _ (add_le_add ih (le_refl (height (n + 1) - height n)))
      by_cases hf : f x ≤ height n
      · rw [min_eq_left hf]
        linarith [min_le_left (f x) (height (n + 1))]
      · rw [min_eq_right (le_of_not_ge hf)]
        linarith [min_le_right (f x) (height (n + 1))]
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hf := hcap n x hx
      rw [min_eq_left hf] at ih
      exact (min_le_left _ _).trans ih

variable [MeasurableSpace α]

/-- Equations (24) and (37): the exceptional integral is bounded by the sum
of the exact height differences times the upper masses of the failure sets.
Index zero corresponds to the chosen starting layer. -/
theorem finite_layers_integral_le
    (ν : Measure α) [IsFiniteMeasure ν] (f : α → ℝ) (hf : Integrable f ν)
    (height mass : ℕ → ℝ) (failure : ℕ → Set α) (n : ℕ)
    (hzero : height 0 = 0) (hstep : Monotone height)
    (hcap : ∀ i x, x ∉ failure i → f x ≤ height i)
    (hterminal : ∀ x, f x ≤ height n)
    (hmeas : ∀ i, MeasurableSet (failure i))
    (hmass : ∀ i < n, ν.real (failure i) ≤ mass i) :
    (∫ x, f x ∂ν) ≤ ∑ i ∈ Finset.range n, (height (i + 1) - height i) * mass i := by
  let layer := fun i => (failure i).indicator (fun _ : α => height (i + 1) - height i)
  have hint (i : ℕ) : Integrable (layer i) ν :=
    (integrable_const _).indicator (hmeas i)
  calc
    (∫ x, f x ∂ν) ≤ ∫ x, ∑ i ∈ Finset.range n, layer i x ∂ν := by
      apply integral_mono hf
      · exact integrable_finsetSum _ (fun i _ => hint i)
      · intro x
        simpa only [hzero, zero_add, min_eq_left (hterminal x), layer] using
          finite_layers_pointwise f height failure hstep hcap n x
    _ = ∑ i ∈ Finset.range n, ν.real (failure i) * (height (i + 1) - height i) := by
      rw [integral_finsetSum _ (fun i _ => hint i)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [layer, integral_eq_setToFun,
        setToFun_indicator_const _ (hmeas i) (measure_ne_top ν (failure i)),
        weightedSMul_apply, smul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range n, (height (i + 1) - height i) * mass i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm (ν.real (failure i))]
      exact mul_le_mul_of_nonneg_left (hmass i (Finset.mem_range.mp hi))
        (sub_nonneg.mpr (hstep (Nat.le_succ i)))

/-- Transfer an unweighted exceptional-set bound to the minor-arc measure
when the normalized density is bounded by `B` throughout that set. -/
theorem failure_density_bound (μ : Measure α) (density : α → ℝ≥0∞)
    {failure : Set α} (hmeas : MeasurableSet failure) {B mass : ℝ≥0∞}
    (hdensity : ∀ x ∈ failure, density x ≤ B) (hmass : μ failure ≤ mass) :
    (∫⁻ x in failure, density x ∂μ) ≤ B * mass := by
  calc
    (∫⁻ x in failure, density x ∂μ) ≤ ∫⁻ _ in failure, B ∂μ :=
      setLIntegral_mono' hmeas hdensity
    _ = B * μ failure := setLIntegral_const failure B
    _ ≤ B * mass := by
      rw [mul_comm B (μ failure), mul_comm B mass]
      exact mul_le_mul_left hmass B

/-- Real-valued version of the density comparison for use in the Bochner
integral bound. -/
theorem failure_density_real_bound (μ : Measure α) [IsFiniteMeasure μ]
    (density : α → ℝ≥0∞) {failure : Set α} (hmeas : MeasurableSet failure)
    {B : ℝ} (hB : 0 ≤ B) (hdensity : ∀ x ∈ failure, density x ≤ ENNReal.ofReal B) :
    (∫⁻ x in failure, density x ∂μ).toReal ≤ B * μ.real failure := by
  have h := failure_density_bound μ density hmeas hdensity (le_refl (μ failure))
  have hfinite : ENNReal.ofReal B * μ failure ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ failure)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono hfinite h

end Layers

section Matrices

variable {ι : Type*} [Fintype ι]

theorem nonnegative_mulVec_mono {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : Monotone A.mulVec := by
  intro u v huv i
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (huv j) (hA i j)

/-- Entrywise Collatz–Wielandt comparison after an anchor calculation.
Here `u` is the anchored body vector and `c • v` is its certified
majorant. The row inequality may be obtained by dividing by positive `v i`. -/
theorem cw_mulVec_pow_bound [DecidableEq ι] {A : Matrix ι ι ℝ} {u v : ι → ℝ}
    {c rate : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c) (hrate : 0 ≤ rate)
    (hanchor : u ≤ c • v) (hrow : A.mulVec v ≤ rate • v) (n : ℕ) :
    (A ^ n).mulVec u ≤ (c * rate ^ n) • v := by
  induction n with
  | zero => simpa only [pow_zero, Matrix.one_mulVec, mul_one] using hanchor
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    apply (nonnegative_mulVec_mono hA ih).trans
    rw [Matrix.mulVec_smul]
    intro i
    change (c * rate ^ n) * A.mulVec v i ≤ (c * rate ^ (n + 1)) * v i
    calc
      _ ≤ (c * rate ^ n) * (rate * v i) :=
        mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hc (pow_nonneg hrate _))
      _ = _ := by rw [pow_succ]; ring

/-- Integrate the comparison against nonnegative output weights, after any
nonnegative initial weight matrices represented by `F`. This covers both the
uniform pure transfer and the Fejér-weighted boundary transfer. -/
theorem cw_transfer_bound [DecidableEq ι] {A F : Matrix ι ι ℝ} {u v w : ι → ℝ}
    {c rate : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hF : ∀ i j, 0 ≤ F i j)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (hrate : 0 ≤ rate)
    (hanchor : u ≤ c • v) (hrow : A.mulVec v ≤ rate • v) (n : ℕ) :
    (∑ i, w i * (F.mulVec ((A ^ n).mulVec u)) i) ≤
      (c * ∑ i, w i * F.mulVec v i) * rate ^ n := by
  have h := nonnegative_mulVec_mono hF (cw_mulVec_pow_bound hA hc hrate hanchor hrow n)
  rw [Matrix.mulVec_smul] at h
  calc
    _ ≤ ∑ i, w i * ((c * rate ^ n) * F.mulVec v i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = _ := by
      rw [show (∑ i, w i * ((c * rate ^ n) * F.mulVec v i)) =
          (c * rate ^ n) * ∑ i, w i * F.mulVec v i by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
      ring

end Matrices

/-- The cap condition in the infinite tail: the slab-density multiplier,
the transfer multiplier and the extra Markov factor have product at most 1. -/
theorem tail_cap_factor {g rate t cap : ℝ}
    (hg : 0 < g) (hrate : 0 < rate) (ht : 0 < t)
    (hcap : (Real.log g + Real.log rate) / t ≤ cap) :
    g * rate * Real.exp (-(t * cap)) ≤ 1 := by
  have hle := (div_le_iff₀ ht).mp hcap
  have hexp : g * rate ≤ Real.exp (t * cap) := by
    rw [← Real.exp_log hg, ← Real.exp_log hrate, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa [mul_comm t cap] using hle
  calc
    _ ≤ Real.exp (t * cap) * Real.exp (-(t * cap)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The density-scaled failure bound at any later length is at most the
anchored bound, allowing the same caps and layer heights on the whole tail. -/
theorem weighted_failure_tail (B : ℕ → ℝ) {C g rate decay : ℝ}
    (hB : ∀ n, 0 ≤ B n) (hC : 0 ≤ C) (hrate : 0 ≤ rate) (hdecay : 0 ≤ decay)
    (hgrowth : ∀ n, B (n + 1) ≤ g * B n) (hfactor : g * rate * decay ≤ 1) (n : ℕ) :
    B n * (C * rate ^ n) * decay ^ n ≤ B 0 * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (g * B n) * (C * rate ^ (n + 1)) * decay ^ (n + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hgrowth n) (mul_nonneg hC (pow_nonneg hrate _)))
          (pow_nonneg hdecay _)
      _ = (g * rate * decay) * (B n * (C * rate ^ n) * decay ^ n) := by
        rw [pow_succ rate, pow_succ decay]
        ring
      _ ≤ 1 * (B n * (C * rate ^ n) * decay ^ n) :=
        mul_le_mul_of_nonneg_right hfactor
          (mul_nonneg (mul_nonneg (hB n) (mul_nonneg hC (pow_nonneg hrate _)))
            (pow_nonneg hdecay _))
      _ ≤ _ := by simpa only [one_mul] using ih

end Linnik
