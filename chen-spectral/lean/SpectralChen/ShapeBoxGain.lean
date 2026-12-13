import SpectralChen.GraphTransfer
import SpectralChen.BoxFamily
import SpectralChen.BoxScale
import SpectralChen.Perturbation

/-!
# Dependence of the row calibration on the two waves

The quotient defining the response need not be bounded near a zero of
the first wave. The weighted response itself is Lipschitz on every
bounded rectangle. The comparison below covers zeros of either wave.
-/

noncomputable section
namespace SpectralChen.ShapeBox
open Wave

def root (x y : ℝ) := response ratio (max (y/x) 0)
def gain (x y : ℝ) := x^2 * root x y

theorem root_pos (x y : ℝ) : 0 ≤ root x y :=
  response_nonneg ratio_ge (le_max_right _ _)

theorem gain_pos (x y : ℝ) : 0 ≤ gain x y :=
  mul_nonneg (sq_nonneg _) (root_pos _ _)

theorem gain_eq (x y : ℝ) :
    ratio * gain x y + gain x y * root x y * (5/6) = max (x*y) 0 := by
  rw [← scaled_positive_part]
  unfold gain root
  linarith only [congrArg (fun t => x^2*t) (response_eq ratio_ge (le_max_right (y/x) 0))]

theorem gain_upper (x y : ℝ) : gain x y ≤ |x| * |y| := by
  rw [← abs_mul]
  have h := max_le (le_abs_self (x*y)) (abs_nonneg _)
  linarith only [gain_eq x y,h,mul_nonneg (gain_pos x y) (root_pos x y),
    mul_nonneg (sub_nonneg.mpr ratio_ge) (gain_pos x y)]

theorem root_upper (x y : ℝ) : |x| * root x y ≤ |y| := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h)
  rw [← mul_assoc,← sq,sq_abs]
  exact gain_upper x y

theorem gain_le {x y u v C : ℝ} (hy : |y| ≤ C) (hu : |u| ≤ C) :
    gain x y - gain u v ≤ 2*C*(|x-u| + |y-v|) := by
  have hc := (abs_nonneg _).trans hy
  have hp := mul_nonneg hc (abs_nonneg (x-u))
  have hq := mul_nonneg hc (abs_nonneg (y-v))
  rcases le_total (gain x y) (gain u v) with hg|hg
  · linarith only [hg,hp,hq]
  rcases le_total (root u v) (root x y) with hr|hr
  · have hh := mul_le_mul hg hr (root_pos _ _) (gain_pos _ _)
    have hs := mul_nonneg (sub_nonneg.mpr ratio_ge) (sub_nonneg.mpr hg)
    have hb : max (x*y) 0 - max (u*v) 0 ≤ C*(|x-u| + |y-v|) := by
      refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
      rw [show x*y-u*v = y*(x-u)+u*(y-v) by ring,mul_add C]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    linarith only [hh,hs,hb,gain_eq x y,gain_eq u v,hp,hq]
  rcases le_total |x| |u| with ha|ha
  · have he : gain x y ≤ gain u v := by
      unfold gain
      apply mul_le_mul _ hr (root_pos _ _) (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    linarith only [he,hp,hq]
  have h₁ : gain x y - gain u v ≤ (|x|-|u|)*((|x|+|u|)*root x y) := by
    rw [← mul_assoc,show (|x|-|u|)*(|x|+|u|) = |x|^2-|u|^2 by ring,sq_abs,sq_abs]
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg u)]
  have h₂ : (|x|+|u|)*root x y ≤ 2*C := by
    linarith only [mul_le_mul_of_nonneg_right ha (root_pos x y),root_upper x y,hy]
  have h₃ := mul_le_mul ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x u)) h₂
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (root_pos x y)) (abs_nonneg _)
  linarith only [h₁,h₃,hq]

theorem gain_lip {x y u v C : ℝ}
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |gain x y - gain u v| ≤ 2*C*(|x-u| + |y-v|) := by
  rw [abs_sub_le_iff]
  refine ⟨gain_le hy hu,?_⟩
  rw [abs_sub_comm x u,abs_sub_comm y v]
  exact gain_le hv hx

end SpectralChen.ShapeBox
