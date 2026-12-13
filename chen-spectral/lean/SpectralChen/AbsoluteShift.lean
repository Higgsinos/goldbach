import SpectralChen.AbsoluteStable

/-!
# Moving the row and column tests inside their support budgets

Only a one-sided displacement is required. In the row the change in
the scalar ratio has the favorable sign. In the column both clipped
values are bounded by the short wave.
-/

noncomputable section
namespace SpectralChen.Absolute
open Wave

lemma root_comparison {s t x y : ℝ} (ht : 1 ≤ t) (hs : t ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    response s x - response t y ≤ |x-y| := by
  have hu := response_nonneg (ht.trans hs) hx
  have hv := response_nonneg ht hy
  rcases le_total (response s x) (response t y) with h|h
  · exact (sub_nonpos.mpr h).trans (abs_nonneg _)
  have h₁ := mul_nonneg (sub_nonneg.mpr hs) hu
  have h₂ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
  have h₃ := pow_le_pow_left₀ hv h 2
  linarith only [response_eq (ht.trans hs) hx,response_eq ht hy,h₁,h₂,h₃,le_abs_self (x-y)]

lemma mass_comparison (x y z : ℝ) :
    firstMass limitRatio x y - firstMass ratio x z ≤ |x*(y-z)| := by
  have hs : ratio ≤ limitRatio := by norm_num [ratio,limitRatio,d₀,c,e,gap,j,beta]
  unfold firstMass
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (root_comparison ratio_ge hs
    (le_max_right (y/x) 0) (le_max_right (z/x) 0)) (sq_nonneg x)).trans ?_
  rw [← abs_of_nonneg (sq_nonneg x),← abs_mul,mul_sub,scaled_positive_part,scaled_positive_part,mul_sub]
  exact abs_max_sub_max_le_abs _ _ _

theorem phi_shift (x y z d : ℝ) :
    Phi limitRatio x y d ≤ Phi ratio x z d + (0.00000002*x^2 + 12500000*(z-y)^2) := by
  have h := cap_one_side (masses_bound limitRatio_ge x y).1 (masses_bound ratio_ge x z).1
    (sq_nonneg d) (sq_nonneg d) (abs_nonneg _) (mass_comparison x y z)
  simp only [sub_self,abs_zero,add_zero] at h
  have ht : |x*(y-z)| ≤ 0.00000002*x^2+12500000*(z-y)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (x - 25000000*(z-y))]
    · linarith only [sq_nonneg (x + 25000000*(z-y))]
  exact (sub_le_iff_le_add'.mp (h.trans ht))

private def half (u v : ℝ) := max (min (u-10*(v-u)) (u+4*(v-u))) 0

private theorem R_halves (u v : ℝ) : R u v = half u v^2 + half (-u) (-v)^2 := by
  unfold half R
  rw [show -v - -u = -(v-u) by ring,mul_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]

private lemma half_change (u v w : ℝ) : half u v - half u w ≤ 10*|v-w| := by
  have h₁ := le_abs_self (v-w)
  have h₂ := neg_le_abs (v-w)
  let f := fun x => min (u-10*(x-u)) (u+4*(x-u))
  have h : f v ≤ f w+10*|v-w| := by
    dsimp only [f]
    rw [← min_add_add_right]
    exact le_min (min_le_of_left_le (by linarith)) (min_le_of_right_le (by linarith))
  change max (f v) 0 - max (f w) 0 ≤ _
  rw [sub_le_iff_le_add']
  exact max_le (h.trans (add_le_add (le_max_left _ _) le_rfl))
    (add_nonneg (le_max_right _ _) (by positivity))

private lemma half_size (u v : ℝ) : half u v ≤ |u| := by
  rw [half]
  refine max_le ?_ (abs_nonneg _)
  apply le_trans _ (le_abs_self u)
  rcases le_total u v with h|h
  · exact min_le_of_left_le (by linarith)
  exact min_le_of_right_le (by linarith)

private lemma half_square (u v w : ℝ) : half u v^2 - half u w^2 ≤ 20*|u| * |v-w| := by
  have h : 0 ≤ half u v + half u w := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have h₁ := mul_le_mul_of_nonneg_right (half_change u v w) h
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (half_size u v) (half_size u w))
    (show 0 ≤ 10*|v-w| by positivity)
  linarith only [h₁,h₂]

lemma R_change (u v w : ℝ) : R u v - R u w ≤ 40*|u| * |v-w| := by
  rw [R_halves,R_halves]
  have h := half_square (-u) (-v) (-w)
  rw [abs_neg,show -v - -w = -(v-w) by ring,abs_neg] at h
  linarith only [h,half_square u v w]

lemma Q_change (u v w : ℝ) : Q u w - Q u v ≤ (|u|+|w|)*|v-w| := by
  have h₁ : -u*(v-w) ≤ |u| * |v-w| := by rw [← abs_mul,neg_mul]; exact neg_le_abs _
  have h₂ : -w*(v-w) ≤ |w| * |v-w| := by rw [← abs_mul,neg_mul]; exact neg_le_abs _
  unfold Q
  linarith only [h₁,h₂,sq_nonneg (v-w),mul_nonneg (abs_nonneg u) (abs_nonneg (v-w)),
    mul_nonneg (abs_nonneg w) (abs_nonneg (v-w))]

theorem J_shift (u v w : ℝ) :
    Q u w - R u w ≤ Q u v - R u v +
      (0.000001*(u^2 + w^2)+500000000*(v-w)^2) := by
  have h₁ := sq_nonneg (|u| - 20500000*|v-w|)
  have h₂ := sq_nonneg (|w| - 500000*|v-w|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₁ h₂
  linarith only [R_change u v w,Q_change u v w,h₁,h₂,sq_nonneg (v-w)]

end SpectralChen.Absolute
