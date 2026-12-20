import Second.Flow.Tensor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Second.Flow

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the primitive conductor of the product mode. -/
def cost (r : ι → ℝ) (A : Finset ι) : ℝ := ∑ p ∈ A, Real.log (r p + 2)

def freqPrice (r : ι → ℝ) (H η c x : ℝ) (A : Finset ι) : ℝ :=
  6 * Real.exp (-x) * (c + η * (H / 2 - x + cost r A))

def attenuation (r : ι → ℝ) (p : ι) (u d : ℝ) : ℝ :=
  (1 + u * r p) * Real.exp (-d)

/-- All charged primitive Fourier coefficients and the full state interval. -/
def Feasible (r : ι → ℝ) (H η c D x β : ℝ) (S : State ι → ℝ) : Prop :=
  (∀ s, 0 ≤ S s ∧ S s ≤ D) ∧
  ∀ A : Finset ι, cost r A ≤ x → |coeff r S A| ≤ β * freqPrice r H η c x A

lemma cost_insert (r : ι → ℝ) {p : ι} {A : Finset ι} (hp : p ∉ A) :
    cost r (insert p A) = Real.log (r p + 2) + cost r A := by
  unfold cost
  rw [Finset.sum_insert hp]

lemma cost_nonneg (r : ι → ℝ) (hr : ∀ p, 0 < r p) (A : Finset ι) :
    0 ≤ cost r A := by
  apply Finset.sum_nonneg
  intro p _
  apply Real.log_nonneg
  linarith [hr p]

lemma freqPrice_shift (r : ι → ℝ) (H η c x d : ℝ) (hη : 0 ≤ η)
    (A B : Finset ι) (hAB : cost r A ≤ cost r B + d) :
    freqPrice r H η c x A ≤ Real.exp (-d) * freqPrice r H η c (x-d) B := by
  unfold freqPrice
  rw [show -(x-d) = d + (-x) by ring, Real.exp_add]
  have hd : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
  calc
    6 * Real.exp (-x) * (c + η * (H / 2 - x + cost r A)) ≤
        6 * Real.exp (-x) * (c + η * (H / 2 - (x-d) + cost r B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hη)
    _ = Real.exp (-d) * (6 * (Real.exp d * Real.exp (-x)) *
        (c + η * (H / 2 - (x-d) + cost r B))) := by
      calc
        _ = (Real.exp (-d) * Real.exp d) * (6 * Real.exp (-x) *
            (c + η * (H / 2 - (x-d) + cost r B))) := by rw [hd, one_mul]
        _ = _ := by ring

lemma attenuation_pos (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u d : ℝ} (hu : 0 ≤ u) :
    0 < attenuation r p u d := by unfold attenuation; positivity

lemma attenuation_lt_one (r : ι → ℝ) (p : ι) (hr : 0 < r p) {u d : ℝ}
    (hu : u < 1) (hd : Real.log (r p + 2) ≤ d) : attenuation r p u d < 1 := by
  have h1 : r p + 2 ≤ Real.exp d := by
    rw [← Real.exp_log (show 0 < r p + 2 by positivity)]
    exact Real.exp_le_exp.mpr hd
  have h2 : 1 + u * r p < Real.exp d := by nlinarith
  unfold attenuation
  calc
    (1 + u * r p) * Real.exp (-d) < Real.exp d * Real.exp (-d) :=
      mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

lemma feasible_mono_beta (r : ι → ℝ) (H η c D x β β' : ℝ) (S : State ι → ℝ)
    (hS : Feasible r H η c D x β S) (hβ : 0 < β) (hβ' : β ≤ β') :
    Feasible r H η c D x β' S := by
  refine ⟨hS.1, ?_⟩
  intro A hA
  have he : 0 ≤ freqPrice r H η c x A := by
    have h0 := (abs_nonneg (coeff r S A)).trans (hS.2 A hA)
    by_contra! hn
    exact (not_lt_of_ge h0) (mul_neg_of_pos_of_neg hβ hn)
  exact (hS.2 A hA).trans (mul_le_mul_of_nonneg_right hβ' he)

/-- The unbiased channel preserves the entire primitive spectral box. -/
lemma feasible_R (r : ι → ℝ) (H η c D x β : ℝ) (p : ι) (hr : 0 < r p)
    (S : State ι → ℝ) (hS : Feasible r H η c D x β S) (hβ : 0 < β) :
    Feasible r H η c D x β (channel r p 0 S) := by
  refine ⟨channel_interval r p hr le_rfl zero_lt_one S hS.1, ?_⟩
  intro A hA
  by_cases hp : p ∈ A
  · rw [coeff_channel_inside r hr 0 S hp, abs_zero]
    exact (abs_nonneg (coeff r S A)).trans (hS.2 A hA)
  · rw [coeff_channel_outside r hr 0 S hp]
    simpa using hS.2 A hA

/-- The tilted channel moves all target conductor constraints to the original box. -/
lemma feasible_L (r : ι → ℝ) (H η c D x β : ℝ) (p : ι) (hr : 0 < r p)
    (S : State ι → ℝ) (hS : Feasible r H η c D x β S) (hβ : 0 < β) (hη : 0 ≤ η)
    {u d : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hd : Real.log (r p + 2) ≤ d) :
    Feasible r H η c D (x-d) (β * attenuation r p u d) (channel r p u S) := by
  have hd0 : 0 ≤ d := (Real.log_nonneg (show 1 ≤ r p + 2 by linarith)).trans hd
  refine ⟨channel_interval r p hr hu hu' S hS.1, ?_⟩
  intro A hA
  have hA0 : cost r A ≤ x := by linarith
  have hAprice := freqPrice_shift r H η c x d hη A A (by linarith)
  have hAerr : |coeff r S A| ≤ β * Real.exp (-d) * freqPrice r H η c (x-d) A := by
    calc
      _ ≤ β * freqPrice r H η c x A := hS.2 A hA0
      _ ≤ β * (Real.exp (-d) * freqPrice r H η c (x-d) A) :=
        mul_le_mul_of_nonneg_left hAprice hβ.le
      _ = _ := by ring
  have hb : 0 ≤ attenuation r p u d := (attenuation_pos r p hr hu).le
  have he : 0 ≤ freqPrice r H η c (x-d) A := by
    have h0 := (abs_nonneg _).trans hAerr
    by_contra! hn
    exact (not_lt_of_ge h0) (mul_neg_of_pos_of_neg (by positivity) hn)
  by_cases hp : p ∈ A
  · rw [coeff_channel_inside r hr u S hp, abs_zero]
    positivity
  · have hAp : cost r (insert p A) ≤ x := by rw [cost_insert r hp]; linarith
    have hApPrice := freqPrice_shift r H η c x d hη (insert p A) A (by rw [cost_insert r hp]; linarith)
    have hApErr : |coeff r S (insert p A)| ≤ β * Real.exp (-d) * freqPrice r H η c (x-d) A := by
      calc
        _ ≤ β * freqPrice r H η c x (insert p A) := hS.2 _ hAp
        _ ≤ β * (Real.exp (-d) * freqPrice r H η c (x-d) A) :=
          mul_le_mul_of_nonneg_left hApPrice hβ.le
        _ = _ := by ring
    rw [coeff_channel_outside r hr u S hp]
    calc
      _ ≤ |coeff r S A| + |u * r p * coeff r S (insert p A)| := abs_sub _ _
      _ = |coeff r S A| + u * r p * |coeff r S (insert p A)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hu hr.le)]
      _ ≤ β * Real.exp (-d) * freqPrice r H η c (x-d) A +
          u * r p * (β * Real.exp (-d) * freqPrice r H η c (x-d) A) :=
        add_le_add hAerr (mul_le_mul_of_nonneg_left hApErr (mul_nonneg hu hr.le))
      _ = _ := by unfold attenuation; ring

/-- Fixed strictly positive parameter used throughout the high cells. -/
def flowParameter : ℝ := 4989 / 5000

lemma flowParameter_pos : 0 < flowParameter := by norm_num [flowParameter]
lemma flowParameter_lt_one : flowParameter < 1 := by norm_num [flowParameter]

end
end Second.Flow


