import SpectralChen.Reflection.GlobalOrderedWindow

noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1600000
variable {x y b : ℝ} {i n m k t : ℕ}

def hump (x : ℝ) := x^2*(1-x)

lemma rise (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 3*y ≤ 2) : hump x ≤ hump y := by
  have h : 0 ≤ x+y-(x^2+x*y+y^2) := by
    nlinarith only [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 2-3*x by linarith) hx,
      mul_nonneg (show 0 ≤ 2-3*y by linarith) (hx.trans hxy)]
  unfold hump
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

lemma fall (hx : 2 ≤ 3*x) (hxy : x ≤ y) : hump y ≤ hump x := by
  have h : x+y ≤ x^2+x*y+y^2 := by
    nlinarith only [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 3*x-2 by linarith) (by linarith : 0 ≤ x),
      mul_nonneg (show 0 ≤ 3*y-2 by linarith) (by linarith : 0 ≤ y),
      mul_nonneg (show 0 ≤ 3*x-2 by linarith) (by linarith : 0 ≤ y),
      mul_nonneg (show 0 ≤ 3*y-2 by linarith) (by linarith : 0 ≤ x)]
  unfold hump
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]

lemma top (hx : 0 ≤ x) : hump x ≤ 4/27 := by
  unfold hump
  linarith only [mul_nonneg (add_nonneg hx (by norm_num : (0:ℝ)≤1/3)) (sq_nonneg (x-2/3))]

lemma correction_mono (hx : 0 ≤ x) (hy : x ≤ y) : Cell.correction x ≤ Cell.correction y := by
  unfold Cell.correction
  gcongr

lemma core_bound {d : Cell} {u : ℝ} (hb : d.b ≤ b) (hx : 0 ≤ x) (hy : x ≤ y)
    (hy' : y ≤ 1) (hu : hump y ≤ u) :
    y * d.W y ≤ u*(1-Cell.correction x/b) := by
  have hy₀ := hx.trans hy
  have hc := d.bpos
  have h₀ : 0 ≤ Cell.correction x := by unfold Cell.correction; positivity
  have h₁ : 0 ≤ 1-Cell.correction x/b := by
    rw [sub_nonneg,div_le_one (hc.trans_le hb)]
    exact (correction_mono hx (hy.trans hy')).trans
      (by norm_num [Cell.correction];linarith [d.bmin])
  have h₂ : Cell.correction x/b ≤ Cell.correction y/d.b :=
    div_le_div₀ (by unfold Cell.correction; positivity) (correction_mono hx hy) hc hb
  rw [Cell.W,Cell.w,ite_eq_left ⟨hy₀,hy'⟩,←mul_assoc,
    show y*(y*(1-y))=hump y by unfold hump;ring]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1)
    (by unfold hump;exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy'))).trans
    (mul_le_mul_of_nonneg_right hu h₁)
end SignedReflection.Reciprocal.Micro
