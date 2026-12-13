import SpectralChen.AbsoluteTests
import SpectralChen.CubatureDual

/-! The row test as a pair of convex perspective inequalities.
All witnesses use polynomial constraints, including at zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def support (r a u : ℝ) := (1168*r + 100*r^3)*u - (584*r^2 + 75*r^4)*a
def second (r s d u v : ℝ) := 20*(2*r*v-r^2*u) + 63*(3*s^2*u-2*s^3*d)

structure Feasible (a b d u v : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hd : 0 ≤ d
  hu : 0 ≤ u
  hv : 0 ≤ v
  hvu : v ≤ u
  left : 584*u^2*a^2 + 25*u^4 ≤ 3000*a^3*b
  right : 20*v^2*d^2 + 63*u^4 ≤ 20*u^2*d^2

variable {a b d u v : ℝ}

private theorem vanish (h : Feasible a b d u v) (ha : a = 0 ∨ d = 0) : u = 0 := by
  by_contra hu
  have hp : 0 < u^4 := pow_pos (lt_of_le_of_ne h.hu (Ne.symm hu)) 4
  rcases ha with h₀|h₀
  · have h₁ := h.left; rw [h₀] at h₁; linarith
  have h₁ := h.right; rw [h₀] at h₁; linarith

theorem sp1 (h : Feasible a b d u v) (r : ℝ) : support r a u ≤ 3000*b := by
  rcases h.ha.eq_or_lt with h₀|hp
  · have hz := vanish h (Or.inl h₀.symm)
    rw [support,hz,← h₀]
    linarith only [h.hb]
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  have hm := mul_nonneg (sq_nonneg (u-r*a))
    (show 0 ≤ 584*a^2 + 25*((u+r*a)^2+2*(r*a)^2) by positivity)
  unfold support
  linarith only [hm,h.left]

theorem sp2 (h : Feasible a b d u v) (r s : ℝ) (hs : 0 ≤ s) :
    second r s d u v ≤ 20*u := by
  rcases h.hu.eq_or_lt with h₀|hp
  · have hv := le_antisymm (h.hvu.trans_eq h₀.symm) h.hv
    rw [second,← h₀,hv]
    -- The cubic tangent needs only nonnegative slopes.
    linarith only [mul_nonneg (pow_nonneg hs 3) h.hd]
  have hd : 0 < d := h.hd.lt_of_ne (fun he => hp.ne' (vanish h (Or.inr he.symm)))
  apply le_of_mul_le_mul_left _ (show 0 < u*d^2 by positivity)
  have h₁ := mul_nonneg (sq_nonneg (v-r*u)) (sq_nonneg d)
  have h₂ := mul_nonneg (sq_nonneg (u-s*d))
    (show 0 ≤ u*(u+2*s*d) by positivity)
  unfold second
  linarith only [h.right,h₁,h₂]

private theorem recoverFirst (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h₁ : ∀ r, support r a u ≤ 3000*b) :
    584*u^2*a^2 + 25*u^4 ≤ 3000*a^3*b := by
  rcases ha.eq_or_lt with h|h
  · have he : u = 0 := by
      by_contra hn
      have hp := hu.lt_of_ne (Ne.symm hn)
      obtain ⟨r,hr⟩ := exists_gt (max 0 (3000*b/u))
      have h₀ : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
      have h₂ := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hr)
      have h₃ := h₁ r
      rw [support,← h] at h₃
      linarith only [h₂,h₃,mul_pos (pow_pos h₀ 3) hp,mul_pos h₀ hp]
    rw [← h,he]; norm_num
  have h₂ := h₁ (u/a)
  unfold support at h₂
  field_simp at h₂
  linarith only [h₂]

private theorem recoverSecond (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h₂ : ∀ r s, 0 ≤ s → second r s d u v ≤ 20*u) :
    20*v^2*d^2 + 63*u^4 ≤ 20*u^2*d^2 := by
  rcases hd.eq_or_lt with h|h
  · have ht := h₂ 0 1 zero_le_one
    rw [second,← h] at ht
    have hz : u = 0 := by linarith only [ht,hu]
    rw [← h,hz]; norm_num
  rcases hu.eq_or_lt with h'|h'
  · have ht := h₂ v 0 le_rfl
    rw [second,← h'] at ht
    have hz : v = 0 := by nlinarith only [ht]
    rw [← h',hz]; norm_num
  have ht := h₂ (v/u) (u/d) (by positivity)
  unfold second at ht
  field_simp at ht
  linarith only [ht]

theorem blendFeasible {a b d u v l : Corner → ℝ} (hl : Barycentric l)
    (h : ∀ i, Feasible (a i) (b i) (d i) (u i) (v i)) :
    Feasible (blend l a) (blend l b) (blend l d) (blend l u) (blend l v) := by
  have hn {f : Corner → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ blend l f :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hl.nonneg i) (hf i))
  have ha := hn (fun i => (h i).ha)
  have hd := hn (fun i => (h i).hd)
  have hu := hn (fun i => (h i).hu)
  refine ⟨ha,hn (fun i => (h i).hb),hd,hu,hn (fun i => (h i).hv),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).hvu (hl.nonneg i),
    recoverFirst ha hu ?_,recoverSecond hd hu ?_⟩
  · intro r
    have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (sp1 (h i) r) (hl.nonneg i)
    simp only [support,blend,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he ⊢
    linarith only [he]
  intro r s hs
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (sp2 (h i) r s hs) (hl.nonneg i)
  simp only [second,blend,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he ⊢
  linarith only [he]

end SpectralChen.Absolute.Mesh

