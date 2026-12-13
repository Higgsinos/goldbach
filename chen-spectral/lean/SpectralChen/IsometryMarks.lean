import SpectralChen.IsometryDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Ordered marks and the stopped transform

A depth n sample uses n uniform fractions. At each mark the current length z
splits into x = zu and z − x. The last piece of length s is forced, and its
measure 1/s is included by multiplying each observation by 1/√s. Coordinates
after the stopping depth are padded by zero. Clipping the fraction only
specifies an extension off the support of Lebesgue measure on the unit interval.
-/

noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

abbrev Stream := ℕ → ℝ
abbrev Sample := ℕ × Stream

def push (p : ℝ × Stream) : Stream
  | 0 => p.1
  | i+1 => p.2 i

theorem measurable_push : Measurable push := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- Product Lebesgue measure for the first n fractions, padded by zeros. -/
def cube : ℕ → Measure Stream
  | 0 => Measure.dirac 0
  | n+1 => ((seg 1).prod (cube n)).map push

instance (n : ℕ) : IsFiniteMeasure (cube n) := by
  induction n with
  | zero => rw [cube]; infer_instance
  | succ n ih => rw [cube]; infer_instance

def law : Measure Sample := Measure.sum fun n => (cube n).map (Prod.mk n)

def clip (u : ℝ) := min (max u 0) 1

/-- Evaluate the alternating difference on a primitive, with the singleton
normalization at the last piece. -/
def stopped {E : Type*} [Sub E] [SMul ℝ E] :
    ℕ → Stream → ℝ → (ℝ → E) → E
  | 0, _, z, A => (Real.sqrt z)⁻¹ • (A z - A 0)
  | n+1, r, z, A =>
    let x := z * clip (r 0)
    stopped n (fun i => r (i+1)) (z-x) (fun t => A t - A (t+x))

def step (t : ℝ) := (Iic t).indicator (fun _ : ℝ => (1:ℝ))

theorem step_mem (z t : ℝ) : MemLp (step t) 2 (seg z) :=
  (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet

def stepClass (z t : ℝ) : Profile z := (step_mem z t).toLp _

/-- Scalar observation on the entire profile space. -/
def observe (z : ℝ) (w : Sample) : Profile z →L[ℝ] ℝ :=
  stopped w.1 w.2 z (fun t => innerSL ℝ (stepClass z t))

theorem observe_apply (z : ℝ) (w : Sample) (f : Profile z) :
    observe z w f = stopped w.1 w.2 z (fun t => ⟪stepClass z t, f⟫) := by
  suffices h : ∀ n r s (A : ℝ → Profile z →L[ℝ] ℝ),
      stopped n r s A f = stopped n r s (fun t => A t f) from h _ _ _ _
  intro n
  induction n with
  | zero => intro r s A; simp only [stopped, smul_apply,
      sub_apply]
  | succ n ih =>
    intro r s A
    simp only [stopped, ih, sub_apply]

theorem step_inner (z t : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (seg z)) :
    ⟪stepClass z t, hf.toLp _⟫ = ∫ u, f u ∂seg (min z t) := by
  unfold stepClass
  rw [inner_integral]
  have he : (fun u => step t u * f u) = (Iic t).indicator f := by
    ext u
    by_cases hu : u ≤ t <;> simp [step, hu]
  rw [he, seg, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]

private theorem measurable_stopped {α : Type*} [MeasurableSpace α] (n : ℕ)
    (r : α → Stream) (s : α → ℝ) (A : α → ℝ → ℝ)
    (hr : Measurable r) (hs : Measurable s)
    (hA : ∀ t : α → ℝ, Measurable t → Measurable (fun a => A a (t a))) :
    Measurable fun a => stopped n (r a) (s a) (A a) := by
  induction n generalizing r s A with
  | zero =>
    simp only [stopped, smul_eq_mul]
    exact hs.sqrt.inv.mul ((hA s hs).sub (hA _ measurable_const))
  | succ n ih =>
    let x := fun a => s a * clip (r a 0)
    have hx : Measurable x := by unfold x clip; fun_prop
    exact ih (fun a i => r a (i+1)) (fun a => s a - x a)
      (fun a t => A a t - A a (t + x a)) (by fun_prop) (hs.sub hx)
      (fun t ht => (hA _ ht).sub (hA _ (ht.add hx)))

theorem measurable_poly (z : ℝ) (p : ℝ[X]) :
    Measurable fun w => observe z w (poly z p) := by
  simp_rw [observe_apply, poly, step_inner]
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_stopped n id (fun _ => z) (fun _ t => ∫ u, p.eval u ∂seg (min z t))
    measurable_id measurable_const
  intro t ht
  have h : Continuous (fun b => ∫ u in (0:ℝ)..b, p.eval u) :=
    intervalIntegral.continuous_primitive p.continuous.intervalIntegrable 0
  have he (b : ℝ) : (∫ u, p.eval u ∂seg b) = ∫ u in (0:ℝ)..max b 0, p.eval u := by
    rcases le_total b 0 with hb | hb
    · simp [seg, Ioc_eq_empty_of_le hb, max_eq_right hb]
    · rw [max_eq_left hb, intervalIntegral.integral_of_le hb]
  simp_rw [he]
  exact h.measurable.comp ((measurable_const.min ht).max measurable_const)

end SpectralChen.Shape
