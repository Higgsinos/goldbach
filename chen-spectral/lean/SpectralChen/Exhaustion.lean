import SpectralChen.Asymptotic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Removing a compact restriction

The order of the limits is fixed. One first chooses a compact set in the
shape space and then lets the even integer grow. No uniformity over a
moving number of prime factors is required.
-/

noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

/-- An abstract transfer criterion from compact tests and a tight majorant.
The parameter-dependent coefficient allows both a Cauchy estimate and
a direct comparison of nonnegative squares. -/
theorem exhaust_tendsto {f X T : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z t : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z)) (hT : Tendsto T evenInfinity (𝓝 t))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ τ : ℝ, 0 < τ → ∃ C : ℝ, ∀ j, ∀ᶠ N in evenInfinity,
       2*τ*|f N - g j N| ≤ C*(X N-Y j N) + τ^2 * T N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε / (|t|+1)
  have hp : 0 < τ := by unfold τ; positivity
  have he : τ * (|t|+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hlt : τ^2*t < 2*τ*ε := by
    have hu : τ * t < ε := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self t) hp.le]
    nlinarith [mul_lt_mul_of_pos_left hu hp, mul_pos hp hε]
  obtain ⟨C,hC⟩ := htail τ hp
  have hl : Tendsto (fun j => C*(z - x j) + τ^2*t + 2*τ*|b j-B|) atTop (𝓝 (τ^2*t)) := by
    have h := ((((tendsto_const_nhds (x := z)).sub htight).const_mul C).add_const (τ^2*t)).add
      ((hb.sub_const B).abs.const_mul (2*τ))
    simpa using h
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hlt)).exists
  have hlim : Tendsto (fun N => C*(X N-Y j N) + τ^2 * T N + 2*τ*|g j N-B|) evenInfinity
      (𝓝 (C*(z - x j) + τ^2*t + 2*τ*|b j-B|)) :=
    (((hX.sub (hY j)).const_mul C).add (hT.const_mul (τ^2))).add
       (((hg j).sub_const B).abs.const_mul (2*τ))
  filter_upwards [hC j, hlim.eventually (gt_mem_nhds hj)] with N hN hN'
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*τ by positivity)
  calc
    2*τ*|f N-B| ≤ 2*τ*(|f N-g j N|+|g j N-B|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hN _
    _ < 2*τ*ε := hN'

/-- The same argument when dropping a positive tail costs at most the
corresponding part of a square. -/
theorem exhaust_nonneg {f X : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ j, ∀ᶠ N in evenInfinity, |f N - g j N| ≤ X N-Y j N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply exhaust_tendsto hX (tendsto_const_nhds (x := (0:ℝ))) hY htight hg hb
  intro τ hτ
  refine ⟨2*τ, fun j => ?_⟩
  filter_upwards [htail j] with N hN
  simp only [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

end SpectralChen
