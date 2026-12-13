import SpectralChen.Perturbation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A division-free extension of both row multipliers. -/

noncomputable section
namespace SpectralChen

def radicand (s A B : ℝ) := s^2 * A^4 + (10/3) * A^2 * max (A*B) 0
def firstMass (s A B : ℝ) := A^2 * response s (max (B/A) 0)
def secondMass (s A B : ℝ) := A^2 * response s (max (B/A) 0) ^ 2 * (5/6)

theorem firstMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    firstMass s A B = 3/5 * (Real.sqrt (radicand s A B) - s*A^2) := by
  let r := max (B/A) 0
  have hr : 0 ≤ r := le_max_right _ _
  have hsp : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 3/5 * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hsq]
  have hd : Real.sqrt (radicand s A B) = A^2 * Real.sqrt (s ^ 2 + 10*r/3) := by
    have h : radicand s A B = (A^2 * Real.sqrt (s ^ 2 + 10*r/3))^2 := by
      rw [mul_pow, hsq, radicand, ← scaled_positive_part]
      dsimp [r]
      ring
    rw [h, Real.sqrt_sq (by positivity)]
  change A^2 * response s r = _
  rw [he, hd]
  ring

theorem secondMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    secondMass s A B = max (A*B) 0 - s * firstMass s A B := by
  rw [← scaled_positive_part, firstMass, secondMass]
  linarith only [congrArg (fun t => A^2 * t)
    (response_eq hs (le_max_right (B/A) 0))]

theorem charge_eq (s A B : ℝ) : charge s A B = firstMass s A B + secondMass s A B := by
  unfold charge penalty firstMass secondMass
  ring

theorem masses_bound {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    0 ≤ firstMass s A B ∧ 0 ≤ secondMass s A B ∧ charge s A B ≤ |A*B| := by
  have hf : 0 ≤ firstMass s A B :=
    mul_nonneg (sq_nonneg _) (response_nonneg hs (le_max_right _ _))
  refine ⟨hf, by unfold secondMass; positivity, ?_⟩
  rw [charge_eq, secondMass_eq hs]
  have hu := max_le (le_abs_self (A*B)) (abs_nonneg _)
  linarith only [hu, le_mul_of_one_le_left hf hs]

theorem sqrt_difference {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u-v| := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.sqrt x - Real.sqrt y ≤ Real.sqrt |x-y| by
    rw [abs_le]
    refine ⟨?_, h u v hu hv⟩
    have h' := h v u hv hu
    rw [abs_sub_comm] at h'
    linarith only [h']
  intro x y hx hy
  rw [sub_le_iff_le_add]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hy]
  linarith only [le_abs_self (x-y),
    mul_nonneg (Real.sqrt_nonneg |x-y|) (Real.sqrt_nonneg y)]

/-- An explicit modulus of continuity. The arguments of the square root
are locally Lipschitz functions of the two wave values. -/
theorem firstMass_modulus {s : ℝ} (hs : 1 ≤ s) (A B A' B' : ℝ) :
    |firstMass s A B - firstMass s A' B'| ≤
      3/5 * (Real.sqrt |radicand s A B - radicand s A' B'| + |s*A^2 - s*A'^2|) := by
  have hn (a b : ℝ) : 0 ≤ radicand s a b := by
    unfold radicand
    have := le_max_right (a*b) (0:ℝ)
    positivity
  rw [firstMass_eq hs, firstMass_eq hs, ← mul_sub, sub_sub_sub_comm,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add_left
    (sqrt_difference (hn A B) (hn A' B')) _)

theorem firstMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => firstMass s (A x) (B x)) := by
  simp_rw [firstMass_eq hs, radicand]
  fun_prop

theorem secondMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => secondMass s (A x) (B x)) := by
  simp_rw [secondMass_eq hs]
  exact ((ha.mul hb).max continuous_const).sub
    (continuous_const.mul (firstMass_continuous hs ha hb))

open MeasureTheory Filter

theorem charge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (ha : Measurable A) (hb : Measurable B)
    (ha₂ : Integrable (fun x => A x ^ 2) μ) (hb₂ : Integrable (fun x => B x ^ 2) μ) :
    Integrable (fun x => charge s (A x) (B x)) μ := by
  have hc : Continuous (fun p : ℝ × ℝ => charge s p.1 p.2) := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (ha.prodMk hb)
  simp only [Function.comp_def] at hm
  apply (ha₂.add hb₂).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := masses_bound hs (A x) (B x)
  have h₀ : 0 ≤ charge s (A x) (B x) := by rw [charge_eq]; exact add_nonneg h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  apply h₃.trans
  simp only [Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (A x + B x), sq_nonneg (A x - B x)]

end SpectralChen
