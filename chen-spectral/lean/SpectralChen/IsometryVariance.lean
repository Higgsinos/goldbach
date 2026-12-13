import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Filter Topology Polynomial
namespace SpectralChen.Shape

/-- Lebesgue measure on the interval of residual lengths. -/
abbrev seg (z : ℝ) : Measure ℝ := volume.restrict (Ioc 0 z)

private theorem ae_neq (μ : Measure ℝ) [NullSingletonClass μ] (t : ℝ) : ∀ᵐ x ∂μ, x ≠ t := by
  rw [ae_iff]
  simp

private theorem on_square {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) ((seg z).prod (seg z)) := by
  unfold seg
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      h.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem variance_integrable {z : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => ∫ t, (f t - f (t+x))^2 ∂seg (z-x)) (seg z) := by
  let F := fun x t => (f t - f (t+x))^2
  let H := fun x t => if x + t ≤ z then F x t else 0
  have h : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hh : Integrable (Function.uncurry H) ((seg z).prod (seg z)) :=
    (on_square h).indicator (s := {p : ℝ × ℝ | p.1 + p.2 ≤ z})
      (measurableSet_le (by fun_prop) measurable_const)
  apply hh.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have he : H x = (Iic (z-x)).indicator (F x) := by
    ext t
    simp [H, Set.indicator, le_sub_iff_add_le']
  change (∫ t, H x t ∂seg z) = ∫ t, F x t ∂seg (z-x)
  rw [he, seg, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    inf_eq_right.mpr (sub_le_self _ hx.1.le)]

private theorem triangle_swap {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) :
    (∫ x, ∫ t, F x t ∂seg (z-x) ∂seg z) =
      ∫ t, ∫ x, F x t ∂seg (z-t) ∂seg z := by
  let H := fun x t => if x + t ≤ z then F x t else 0
  have hh : Integrable (Function.uncurry H) ((seg z).prod (seg z)) := by
    exact (on_square h).indicator (s := {p : ℝ × ℝ | p.1 + p.2 ≤ z})
      (measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ∫ x, ∫ t, H x t ∂seg z ∂seg z := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have he : H x = (Iic (z-x)).indicator (F x) := by
        ext t
        simp [H, Set.indicator, le_sub_iff_add_le']
      dsimp only [seg]
      rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hx.1.le)]
    _ = ∫ t, ∫ x, H x t ∂seg z ∂seg z := integral_integral_swap hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : (fun x => H x t) = (Iic (z-t)).indicator (fun x => F x t) := by
        ext x
        simp [H, Set.indicator, le_sub_iff_add_le]
      dsimp only [seg]
      rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ ht.1.le)]

private theorem twice_triangle {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) (hs : ∀ t u, F t u = F u t) :
    2 * (∫ x, ∫ t, F t (t+x) ∂seg (z-x) ∂seg z) =
    ∫ t, ∫ u, F t u ∂seg z ∂seg z := by
  let H := fun t u => if t < u then F t u else 0
  have hi : Integrable (Function.uncurry H) ((seg z).prod (seg z)) := by
    exact (on_square h).indicator (s := {p : ℝ × ℝ | p.1 < p.2})
      (measurableSet_lt measurable_fst measurable_snd)
  have hu : (∫ x, ∫ t, F t (t+x) ∂seg (z-x) ∂seg z) = ∫ t, ∫ u, H t u ∂seg z ∂seg z := by
    rw [triangle_swap (F := fun x t => F t (t+x))
      (h.comp (show Continuous (fun p : ℝ × ℝ => (p.2, p.2+p.1)) by fun_prop))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have he : H t = (Ioi t).indicator (F t) := by ext; simp [H, Set.indicator]
    dsimp only [seg]
    rw [he, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
      max_eq_right ht.1.le, ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2),
      intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
      intervalIntegral.integral_of_le ht.2]
  rw [hu, two_mul]
  conv_lhs => rhs; rw [integral_integral_swap hi]
  refine (integral_add hi.integral_prod_left hi.integral_prod_right).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  have h1 : Integrable (H t) (seg z) := by
    have hc : Continuous (F t) := h.comp (show Continuous (fun u => (t,u)) by fun_prop)
    exact Integrable.indicator (μ := seg z) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (s := Ioi t) measurableSet_Ioi
  have h2 : Integrable (fun u => H u t) (seg z) := by
    have hc : Continuous (fun u => F u t) := h.comp (show Continuous (fun u => (u,t)) by fun_prop)
    exact Integrable.indicator (μ := seg z) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (s := Iio t) measurableSet_Iio
  refine (integral_add h1 h2).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_neq (seg z) t] with u hne
  rcases hne.lt_or_gt with hu' | hu'
  · simp [H, hu', hu'.not_gt, hs u t]
  · simp [H, hu', hu'.not_gt]

/-- Splitting the first marked factor gives exactly the variance on the interval. -/
theorem variance {f : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hf : Continuous f) :
    z * (∫ t, f t ^ 2 ∂seg z) = (∫ t, f t ∂seg z)^2 +
      ∫ x, ∫ t, (f t - f (t+x))^2 ∂seg (z-x) ∂seg z := by
  let F := fun t u => (f t - f u)^2
  have he := twice_triangle (z := z) (F := F)
    (by unfold F Function.uncurry; fun_prop) (fun t u => by unfold F; ring)
  have hc (g : ℝ → ℝ) (hg : Continuous g) : Integrable g (seg z) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconst (c : ℝ) : (∫ _ : ℝ, c ∂seg z) = z*c := by
    rw [seg, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hz, smul_eq_mul]
  have hi (t : ℝ) : (∫ u, F t u ∂seg z) =
      z * f t ^ 2 + (∫ u, f u ^ 2 ∂seg z) - (2 * (∫ u, f u ∂seg z)) * f t := by
    have hr : F t = fun u => (f t)^2 + (f u)^2 - (2*f t)*f u := by
      ext u; unfold F; ring
    rw [hr, integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)), hconst, integral_const_mul]
    ring
  simp_rw [hi] at he
  rw [integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)), hconst,
    integral_const_mul, integral_const_mul] at he
  unfold F at he
  linarith only [he]

/-- The one-mark recursion is triangular on polynomial profiles. -/
theorem unique_poly (J : ℝ → ℝ[X] → ℝ) (zero : ∀ z > 0, J z 0 = 0)
    (rec : ∀ z > 0, ∀ p : ℝ[X], z * J z p = (∫ t, p.eval t ∂seg z)^2 +
      ∫ x, J (z-x) (p - taylor x p) ∂seg z)
    (p : ℝ[X]) (z : ℝ) (hz : 0 < z) :
    J z p = ∫ t, (p.eval t)^2 ∂seg z := by
  induction p using Polynomial.degree_lt_wf.induction generalizing z with
  | h p ih =>
    by_cases hp : p = 0
    · simp [hp, zero z hz]
    apply mul_left_cancel₀ hz.ne'
    rw [rec z hz, variance hz.le p.continuous]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_neq (seg z) z] with x hx hne
    rw [ih (p - taylor x p)
      (degree_sub_lt_left (degree_taylor p x).symm hp (leadingCoeff_taylor x p).symm)
      _ (sub_pos.mpr (lt_of_le_of_ne hx.2 hne))]
    simp only [eval_sub, taylor_eval]

end SpectralChen.Shape
