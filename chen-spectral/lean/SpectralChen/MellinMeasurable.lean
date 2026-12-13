import SpectralChen.MellinDominated
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Measurability of all the Euler kernels on frequency space -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory

def M₀ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₀ N (shift N p.1) (shift N p.2)

def M₁ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₁ N (shift N p.1) (shift N p.2)/singularSeries N

def MStar (N r : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*KStar N r (shift N p.1) (shift N p.2)/singularSeries N

def M₂ (N : ℕ) (p : Four) := (Real.log N:ℂ)^2 *
  K₂ N (shift N p.1.1) (shift N p.1.2) (shift N p.2.1) (shift N p.2.2)/singularSeries N

lemma measurable_M₀ (N : ℕ) : StronglyMeasurable (M₀ N) := by
  have h : StronglyMeasurable (fun p : Plane => ∏' q, raw₀ N (shift N p.1) (shift N p.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₀ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₀ Bp B phase shift line
    split <;> fun_prop (disch := simp [q.prop.ne_zero])
  exact stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)

lemma measurable_M₁ (N : ℕ) : StronglyMeasurable (M₁ N) := by
  have h : StronglyMeasurable (fun p : Plane => K₁ N (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₁ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₁ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_MStar (N r : ℕ) : StronglyMeasurable (MStar N r) := by
  have h : StronglyMeasurable (fun p : Plane => KStar N r (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => rawStar N r (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    by_cases hr : q.val ∣ r <;> by_cases hn : q.val ∣ N <;>
      simp only [rawStar,raw₁,hr,hn,ite_true,ite_false,Bp,B,phase,shift,line] <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_M₂ (N : ℕ) : StronglyMeasurable (M₂ N) := by
  have h : StronglyMeasurable (fun p : Four => ∏' q, raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Four) => raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₂ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)).mul
    (stronglyMeasurable_const (b := (singularSeries N : ℂ)⁻¹))

def weight (f g : ℝ → ℂ) (p : Plane) := f p.1*g p.2

theorem weight_measurable {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    AEStronglyMeasurable (weight f g) planar :=
  (hf.integrable.mul_prod hg.integrable).aestronglyMeasurable

end SpectralChen.Mellin
