import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vertex interpolation and the parity projections

The reciprocal-product lemma applies both to the three-factor density on
triangles and to each of the six two-factor densities on tetrahedra.
The second part treats the perspective of a square, including the boundary
where the residual length vanishes.
-/

noncomputable section
open Real Set
namespace SpectralChen.Cubature

variable {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ]

def blend (l f : ι → ℝ) := ∑ i, l i * f i

structure Barycentric (l : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ l i
  total : ∑ i, l i = 1

variable {l : ι → ℝ}

theorem Barycentric.pos (hl : Barycentric l) {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    0 < blend l f := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < l i := by
    by_contra! h
    have hn : (∑ i, l i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    rw [hl.total] at hn
    exact one_pos.not_ge hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j) (hf j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi (hf i)⟩

private theorem exp_neg_logs (f : β → ℝ) (hf : ∀ i, 0 < f i) :
    exp (-(∑ i, log (f i))) = 1 / ∏ i, f i := by
  rw [← log_prod (fun i _ => (hf i).ne'), exp_neg,
    exp_log (Finset.prod_pos (fun i _ => hf i)), one_div]

theorem reciprocal_product (hl : Barycentric l) (p : β → ι → ℝ)
    (hp : ∀ j i, 0 < p j i) :
    1 / (∏ j, blend l (p j)) ≤ blend l (fun i => 1 / ∏ j, p j i) := by
  let r := fun i => -(∑ j, log (p j i))
  have hx : -(∑ j, log (blend l (p j))) ≤ ∑ i, l i * r i := by
    simp only [r, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := p j)
      (fun i _ => hl.nonneg i) hl.total (fun i _ => hp j i)
  rw [← exp_neg_logs _ (fun j => hl.pos (hp j))]
  refine (exp_le_exp.mpr hx).trans ?_
  have he := convexOn_exp.map_sum_le (p := r) (fun i _ => hl.nonneg i) hl.total
    (fun _ _ => mem_univ _)
  simpa only [blend, smul_eq_mul, r, exp_neg_logs _ (fun j => hp j _)] using he

/-- A sum of reciprocal products may be rounded up once at each vertex. -/
theorem upper_density (hl : Barycentric l) (p : κ → β → ι → ℝ)
    (hp : ∀ k j i, 0 < p k j i) (W : ι → ℝ)
    (hw : ∀ i, (∑ k, 1 / ∏ j, p k j i) ≤ W i) :
    (∑ k, 1 / ∏ j, blend l (p k j)) ≤ blend l W := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => reciprocal_product hl (p k) (hp k))).trans ?_
  unfold blend
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hw i) (hl.nonneg i)

/-- For the even projection, take M = 0. For the odd projection
M is the corresponding linear combination of first moments. -/
def gram (L M s : ℝ) := L - M^2/s

def plane (k L M s : ℝ) := L - 2*k*M + k^2*s

theorem gram_le_plane (k L M s : ℝ) (hs : 0 ≤ s) (hz : s = 0 → M = 0) :
    gram L M s ≤ plane k L M s := by
  rcases hs.eq_or_lt with h|h
  · simp [gram, plane, ← h, hz h.symm]
  · rw [gram, plane, sub_le_comm, le_div_iff₀ h]
    nlinarith only [sq_nonneg (M-k*s)]

theorem plane_exact (L M s : ℝ) : plane (M/s) L M s = gram L M s := by
  by_cases hs : s = 0
  · simp [gram, plane, hs]
  unfold plane gram
  field_simp
  ring

theorem blend_plane (k : ℝ) (l L M s : ι → ℝ) :
    blend l (fun i => plane k (L i) (M i) (s i)) =
      plane k (blend l L) (blend l M) (blend l s) := by
  simp only [plane, blend, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Concavity in every fixed quadratic-form direction. No normalization
of the coefficients is needed because the perspective is homogeneous. -/
theorem concave_gram (hl : ∀ i, 0 ≤ l i) (L M s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, s i = 0 → M i = 0) :
    blend l (fun i => gram (L i) (M i) (s i)) ≤
    gram (blend l L) (blend l M) (blend l s) := by
  rw [← plane_exact, ← blend_plane]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (gram_le_plane _ _ _ _ (hs i) (hz i)) (hl i)

theorem gram_scale (c L M s : ℝ) : gram (c*L) (c*M) (c*s) = c * gram L M s := by
  by_cases hc : c = 0
  · simp [hc, gram]
  by_cases hs : s = 0
  · simp [hs, gram]
  unfold gram
  field_simp

end SpectralChen.Cubature
