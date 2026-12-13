import SpectralChen.AbsoluteStable

/-!
# Pointwise comparison with a clipped long wave

The proof uses the two endpoint values of the affine map on [-10,4].
It applies at every pair and includes the zero of either wave.
-/
noncomputable section
namespace SpectralChen.Absolute

private lemma quarter_square {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hl : g ≤ t/2) (x y : ℝ) :
    g*(x*y) ≤ g^2/t*x^2 + t*y^2/4 := by
  rcases ht.eq_or_lt with h|h
  · have hz : g=0 := by linarith
    simp [← h,hz]
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ h]
  linarith only [sq_nonneg (2*g*x-t*y)]

private lemma dual {g t x y : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hl : g ≤ t/2) (hx : 0 ≤ x) :
    g*(x^2 - 3*x*y - 7*|x*y|) ≤
      g^2/t*x^2 + t*max (min (x-10*y) (x+4*y)) 0 ^ 2/4 := by
  have h : x^2-3*x*y-7*|x*y| ≤ x*min (x-10*y) (x+4*y) := by
    rw [mul_min_of_nonneg _ _ hx]
    exact le_min (by linarith only [le_abs_self (x*y)]) (by linarith only [neg_le_abs (x*y)])
  have h' := h.trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) hx)
  exact (mul_le_mul_of_nonneg_left h' hg).trans (quarter_square hg ht hl x _)

theorem residual {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hl : g ≤ t/2)
    (u v : ℝ) :
    g*(u^2-3*u*(v-u)-7*|u*(v-u)|) ≤ g^2/t*u^2 + t*R u v/4 := by
  unfold R
  rcases le_total 0 u with h|h
  · refine (dual (y := v-u) hg ht hl h).trans ?_
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs := dual (y := -(v-u)) hg ht hl (neg_nonneg.mpr h)
  rw [neg_sq,neg_mul_neg,show 3*(-u)*(-(v-u)) = 3*u*(v-u) by ring,
    show -u-10*(-(v-u))= -u+10*(v-u) by ring,
    show -u+4*(-(v-u))= -u-4*(v-u) by ring] at hs
  refine hs.trans ?_
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem local_bound {g f G t u v j : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hl : g ≤ t/2) (hh : g ≤ G) (hf : f=g-g^2/t)
    (hj : j ≤ Q u v - R u v) :
    f*u^2 - 3*(g*(u*v)-g*u^2) + (1/4)*(t*j-t*Q u v) ≤ 7*(G*|u*(v-u)|) := by
  rw [hf]
  have hb := residual hg ht hl u v
  have hc := mul_le_mul_of_nonneg_left hj ht
  have hd := mul_le_mul_of_nonneg_right hh (abs_nonneg (u*(v-u)))
  linarith only [hb,hc,hd]

end SpectralChen.Absolute
