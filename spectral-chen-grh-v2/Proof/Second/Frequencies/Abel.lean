import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite signed samples and their trigonometric moments

The boundary contribution and the total variation of the wave are
kept separately. All integrals use a common closed interval. -/
noncomputable section
namespace Second.Frequencies
open MeasureTheory Real
open scoped BigOperators

variable {ι : Type*} {a b R : ℝ} {P : Finset ι} {w x : ι → ℝ}

def cumulative (P : Finset ι) (w x : ι → ℝ) (u : ℝ) :=
  ∑ i ∈ P, if x i ≤ u then w i else 0

theorem cumulative_right (hx : ∀ i ∈ P, x i ∈ Set.Icc 0 R) :
    cumulative P w x R = ∑ i ∈ P, w i :=
  Finset.sum_congr rfl fun i hi => ite_eq_left (hx i hi).2

private theorem integrate {f d : ℝ → ℝ}
    (hab : a ≤ b) (hc : Continuous d) (hd : ∀ u, HasDerivAt f (d u) u) :
    (∫ u in Set.Icc a b, d u) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)

private def step (x w : ℝ) (d : ℝ → ℝ) :=
  (Set.Ici x).indicator fun u => w * d u

private theorem integral_step {f d : ℝ → ℝ} (a x R : ℝ) (hx : x ∈ Set.Icc 0 R)
    (hc : Continuous d) (hd : ∀ u, HasDerivAt f (d u) u) :
    (∫ u in Set.Icc 0 R, step x a d u) = a * (f R - f x) := by
  have h : Set.Icc 0 R ∩ Set.Ici x = Set.Icc x R := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩
  unfold step
  rw [setIntegral_indicator measurableSet_Ici,h,integral_const_mul,integrate hx.2 hc hd]

private theorem step_integrable (x w R : ℝ) {d : ℝ → ℝ} (hc : Continuous d) :
    IntegrableOn (step x w d) (Set.Icc 0 R) := by
  have hi : IntegrableOn (fun u => w * d u) (Set.Icc 0 R) :=
    (continuous_const.mul hc).integrableOn_Icc
  exact Integrable.indicator hi measurableSet_Ici

/-- Integration by parts against a finite measure centered by Lebesgue
measure. The chosen primitive of the wave returns to its initial value. -/
theorem abel_wave {f d g : ℝ → ℝ}
    (hR : 0 ≤ R) (hx : ∀ i ∈ P, x i ∈ Set.Icc 0 R)
    (hc : Continuous d) (hd : ∀ u, HasDerivAt f (d u) u)
    (hg : ∀ u, HasDerivAt g (f u) u) (hp : g R = g 0) :
    (∑ i ∈ P, w i * f (x i)) =
       (cumulative P w x R - R)*f R -
       ∫ u in Set.Icc 0 R, (cumulative P w x u - u)*d u := by
  have hgf : ∀ u, HasDerivAt (fun y => y*f y-g y) (u*d u) u := by
    intro u
    convert ((hasDerivAt_id' u).mul (hd u)).sub (hg u) using 1
    ring
  have hid := continuous_id.mul hc
  have int_main := integrate hR hid hgf
  have hs : ∀ i ∈ P, Integrable (step (x i) (w i) d)
      (volume.restrict (Set.Icc 0 R)) := fun i _ => step_integrable _ _ _ hc
  have hm : Integrable (fun u => u*d u) (volume.restrict (Set.Icc 0 R)) :=
    hid.integrableOn_Icc
  have hv : ∀ u, (cumulative P w x u - u)*d u =
             (∑ i ∈ P, step (x i) (w i) d u) - u*d u := by
    intro u
    rw [sub_mul,cumulative,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [step,Set.indicator,Set.mem_Ici]
    split <;> simp
  simp_rw [hv]
  rw [integral_sub (integrable_finsetSum P hs) hm, integral_finsetSum P hs]
  have hh : (∑ i ∈ P, ∫ u in Set.Icc 0 R, step (x i) (w i) d u) =
            (∑ i ∈ P, w i)*f R - ∑ i ∈ P, w i*f (x i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [integral_step _ _ _ (hx i hi) hc hd, mul_sub]
  change (∫ u in Set.Icc 0 R, u*d u) = R*f R-g R-(0*f 0-g 0) at int_main
  rw [hh,int_main,hp,cumulative_right hx]
  ring

theorem abel_wave_bound {f d g : ℝ → ℝ} {E A B : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i ∈ P, x i ∈ Set.Icc 0 R)
    (hc : Continuous d) (hd : ∀ u, HasDerivAt f (d u) u)
    (hg : ∀ u, HasDerivAt g (f u) u) (hp : g R = g 0)
    (he : ∀ u ∈ Set.Icc 0 R, |cumulative P w x u - u| ≤ E)
    (ha : |f R| ≤ A) (hb : ∀ u, |d u| ≤ B) :
    |∑ i ∈ P, w i * f (x i)| ≤ E*(A+B*R) := by
  rw [abel_wave hR hx hc hd hg hp]
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Set.Icc 0 R) (f:=fun u => (cumulative P w x u-u)*d u)
    (C:=E*B) measure_Icc_lt_top
    (fun u hu => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (he u hu) (hb u) (abs_nonneg _)
        ((abs_nonneg _).trans (he u hu)))
  rw [Real.norm_eq_abs,Real.volume_real_Icc_of_le hR,sub_zero] at hi
  have heR := he R ⟨hR,le_rfl⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul heR ha (abs_nonneg _) ((abs_nonneg _).trans heR)) hi
end Second.Frequencies

