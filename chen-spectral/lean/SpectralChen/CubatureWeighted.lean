import SpectralChen.Cubature
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the weighted supporting plane on a simplex

The hypotheses use the pair moments of the barycentric coordinates. For
a tetrahedron with uniform probability measure the denominator is 20.
-/

noncomputable section
open MeasureTheory Filter
namespace SpectralChen.Cubature

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

structure Moments (μ : Measure Ω) (l : Ω → ι → ℝ) (q : ℝ) : Prop where
  coords : ∀ᵐ x ∂μ, Barycentric (l x)
  pair : ∀ i j, Integrable (fun x => l x i * l x j) μ
  moment : ∀ i j, (∫ x, l x i * l x j ∂μ) = (1 + if i = j then 1 else 0) / q

def weights (W : ι → ℝ) (i : ι) := W i + ∑ j, W j

variable {μ : Measure Ω} {l : Ω → ι → ℝ} {q : ℝ}

theorem Moments.product (h : Moments μ l q) (W H : ι → ℝ) :
    Integrable (fun x => blend (l x) W * blend (l x) H) μ ∧
    (∫ x, blend (l x) W * blend (l x) H ∂μ) = blend (weights W) H / q := by
  let F := fun j i x => (W i * H j) * (l x i * l x j)
  have hF (j i) : Integrable (F j i) μ := (h.pair i j).const_mul _
  have hg (j) : Integrable (fun x => ∑ i, F j i x) μ :=
    integrable_finsetSum _ (fun i _ => hF j i)
  have he (x) : blend (l x) W * blend (l x) H = ∑ j, ∑ i, F j i x := by
    simp only [blend, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by unfold F; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j), blend, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => hF j i)]
  simp only [F, integral_const_mul, h.moment]
  have hh (i : ι) : W i * H j * ((1 + if i = j then 1 else 0) / q) =
      W i * H j / q + if i = j then W i * H j / q else 0 := by
    split <;> ring
  simp_rw [hh]
  simp [weights, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  ring

def estimate (W L M s : ι → ℝ) (q : ℝ) :=
  gram (blend (weights W) L) (blend (weights W) M) (blend (weights W) s) / q

def value (l L M s : ι → ℝ) := gram (blend l L) (blend l M) (blend l s)

def support (W L M s l : ι → ℝ) :=
  let k := blend (weights W) M / blend (weights W) s
  blend l W * plane k (blend l L) (blend l M) (blend l s)

theorem Moments.support_mean (h : Moments μ l q) (W L M s : ι → ℝ) :
    Integrable (fun x => support W L M s (l x)) μ ∧
    (∫ x, support W L M s (l x) ∂μ) = estimate W L M s q := by
  let k := blend (weights W) M / blend (weights W) s
  have hp := h.product W (fun i => plane k (L i) (M i) (s i))
  simp only [blend_plane, k, plane_exact] at hp
  exact hp

omit [DecidableEq ι] in
theorem density_support (l W L M s : ι → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hu : w ≤ blend l W)
    (hs : 0 ≤ blend l s) (hz : blend l s = 0 → blend l M = 0)
    (hn : 0 ≤ value l L M s) :
    w * value l L M s ≤ support W L M s l :=
  (mul_le_mul_of_nonneg_right hu hn).trans
    (mul_le_mul_of_nonneg_left (gram_le_plane _ _ _ _ hs hz) (hw.trans hu))

theorem Moments.upper (h : Moments μ l q) (W L M s : ι → ℝ) (w : Ω → ℝ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ blend (l x) W)
    (hs : ∀ᵐ x ∂μ, 0 < blend (l x) s)
    (hn : ∀ᵐ x ∂μ, 0 ≤ value (l x) L M s)
    (hm : AEStronglyMeasurable (fun x => w x * value (l x) L M s) μ) :
    Integrable (fun x => w x * value (l x) L M s) μ ∧
    (∫ x, w x * value (l x) L M s ∂μ) ≤ estimate W L M s q := by
  obtain ⟨hi,he⟩ := h.support_mean W L M s
  have hu : ∀ᵐ x ∂μ, w x * value (l x) L M s ≤ support W L M s (l x) := by
    filter_upwards [hw, hs, hn] with x h₁ h₂ h₃
    exact density_support _ _ _ _ _ _ h₁.1 h₁.2 h₂.le (fun e => (h₂.ne' e).elim) h₃
  have hf : Integrable (fun x => w x * value (l x) L M s) μ := by
    apply hi.mono' hm
    filter_upwards [hw, hn, hu] with x h₁ h₂ h₃
    rw [Real.norm_of_nonneg (mul_nonneg h₁.1 h₂)]
    exact h₃
  exact ⟨hf,(integral_mono_ae hf hi hu).trans_eq he⟩

def centroid (W : ι → ℝ) (i : ι) := weights W i / ∑ j, weights W j

omit [DecidableEq ι] in
theorem centroid_barycentric [Nonempty ι] {W : ι → ℝ} (hw : ∀ i, 0 < W i) :
    Barycentric (centroid W) := by
  have hp (i) : 0 < weights W i :=
    add_pos (hw i) (Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  exact ⟨fun i => div_nonneg (hp i).le hq.le, by
    simp only [centroid, ← Finset.sum_div, div_self hq.ne']⟩

omit [DecidableEq ι] in
theorem centroid_formula (W L M s : ι → ℝ) (q : ℝ) (h : (∑ j, weights W j) ≠ 0) :
    estimate W L M s q = ((∑ j, weights W j) / q) * value (centroid W) L M s := by
  let C := ∑ j, weights W j
  have he (A : ι → ℝ) : blend (weights W) A = C * blend (centroid W) A := by
    rw [blend, blend, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change weights W i * A i = C * (weights W i / C * A i)
    have hc : C ≠ 0 := h
    field_simp
  rw [estimate, he, he, he, gram_scale, value]
  change C * _ / q = C / q * _
  ring

end SpectralChen.Cubature
