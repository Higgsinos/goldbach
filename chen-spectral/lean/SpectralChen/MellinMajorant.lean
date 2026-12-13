import SpectralChen.MellinCurve
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# An integrable majorant with room for logarithmic losses

For a pair of vertical frequencies set P = |z||w||1+i(s+t)|.
The majorant P^(-3/4) still absorbs P^(1/4) of growth over the
limiting density. Taking the largest of the three brackets reduces the
integrability assertion to three products of integrable one-variable
functions, two of them in sheared coordinates.
-/

noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Real

def height (s t : ℝ) := ‖line s‖ * ‖line t‖ * ‖line (s+t)‖
def envelope (p : ℝ × ℝ) := (height p.1 p.2)^(-(3/4:ℝ))
def decay (s : ℝ) := ‖line s‖^(-(9/8:ℝ))

lemma line_norm_sq (s : ℝ) : ‖line s‖^2 = 1+s^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,line_re,line_im]; ring

lemma line_norm_pos (s : ℝ) : 0 < ‖line s‖ := norm_pos_iff.mpr (line_ne s)

lemma line_norm_ge (s : ℝ) : 1 ≤ ‖line s‖ := by
  nlinarith [line_norm_sq s,norm_nonneg (line s),sq_nonneg s]

lemma height_ge (s t : ℝ) : 1 ≤ height s t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (line_norm_ge s) (line_norm_ge t)) (line_norm_ge _)

lemma height_pos (s t : ℝ) : 0 < height s t := zero_lt_one.trans_le (height_ge s t)

lemma decay_integrable : Integrable decay := by
  have h : decay = fun s : ℝ => (1+‖s‖^2)^(-(9/8:ℝ)/2) := by
    funext s
    rw [decay,Real.norm_eq_abs,sq_abs,← line_norm_sq,← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [h]
  exact integrable_rpow_neg_one_add_norm_sq (by norm_num)

set_option maxHeartbeats 600000 in
lemma decay_shear : Integrable (fun p : ℝ × ℝ => decay p.1 * decay (p.1+p.2)) (volume.prod volume) := by
  exact (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (decay_integrable.mul_prod decay_integrable)

lemma two_brackets {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c) :
    (a*b*c)^(-(3/4:ℝ)) ≤ a^(-(9/8:ℝ))*b^(-(9/8:ℝ)) := by
  have hc := ha.trans_le hac
  have h : (a*b)^3 ≤ (a*b*c)^2 := by
    rw [pow_succ,mul_pow (a*b) c]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hac hbc hb.le hc.le) (sq_nonneg _)
  have hm := Real.rpow_le_rpow_of_nonpos (by positivity) h
    (by norm_num : -(3/8:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    Real.mul_rpow ha.le hb.le] at hm
  norm_num at hm
  exact hm

lemma envelope_le (s t : ℝ) : envelope (s,t) ≤
    decay s * decay t + decay s * decay (s+t) + decay t * decay (s+t) := by
  have hd (u : ℝ) : 0 ≤ decay u := by unfold decay; positivity
  have ha := line_norm_pos s
  have hb := line_norm_pos t
  have hc := line_norm_pos (s+t)
  change (‖line s‖*‖line t‖*‖line (s+t)‖)^(-(3/4:ℝ)) ≤ _
  rcases le_total ‖line s‖ ‖line t‖ with h|h
  · rcases le_total ‖line t‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb (h.trans h') h').trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_right_comm ‖line s‖]
      exact (two_brackets ha hc h h').trans
        ((le_add_of_nonneg_left (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
  · rcases le_total ‖line s‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb h' (h.trans h')).trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_comm ‖line s‖,mul_right_comm ‖line t‖]
      exact (two_brackets hb hc h h').trans (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg (hd _) (hd _)) (mul_nonneg (hd _) (hd _))))

set_option maxHeartbeats 600000 in
theorem envelope_integrable : Integrable envelope (volume.prod volume) := by
  have hm : Continuous envelope := by
    have h : Continuous (fun p : ℝ × ℝ => height p.1 p.2) := by
      have := continuous_line
      unfold height
      fun_prop
    exact h.rpow_const (fun p => Or.inl (height_pos p.1 p.2).ne')
  have h := ((decay_integrable.mul_prod decay_integrable).add decay_shear).add decay_shear.swap
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖envelope p‖ ≤ decay p.1*decay p.2 + decay p.1*decay (p.1+p.2) +
    decay p.2*decay (p.2+p.1)
  rw [Real.norm_of_nonneg (show 0 ≤ envelope p from Real.rpow_nonneg (height_pos _ _).le _),
    add_comm p.2 p.1]
  exact envelope_le _ _

end SpectralChen.Mellin
