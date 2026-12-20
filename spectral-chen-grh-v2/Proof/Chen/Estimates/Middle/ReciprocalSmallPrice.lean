import Chen.Estimates.Middle.ReciprocalSmallT16
import Chen.Estimates.Upper.ReciprocalS09Price

noncomputable section
namespace SignedReflection.Reciprocal.Window.Small
open Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1000000
variable (d : Cell) {A v u : ℝ}

lemma rel15 (hA : 15.16 ≤ A) : rel A ≤ 0.01 := by
  have h : 1024 ≤ exp (15.16/2) := by
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<1024),show (1024:ℝ)=2^10 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  apply (rel_decreasing (by norm_num) hA).trans
  rw [rel,neg_div,exp_neg]
  field_simp
  linarith only [h]

def cost (A : ℝ) := loss A * 1.42

lemma allowance15 (hA : 15.16 ≤ A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) ≤ cost A := by
  have ha : 0 < A := by linarith
  have hl : log (1+v/A) ≤ 0.694 := (log_le_log (by positivity)
    (show 1+v/A ≤ 2 by linarith only [(div_le_one ha).mpr hv'])).trans
    (by linarith only [log_two_lt_d9])
  have hr := rel15 hA
  have hp : 0 ≤ rel A := by unfold rel; positivity
  have h : 2*rel A/A ≤ 1/100 := by
    rw [div_le_iff₀ ha]
    linarith
  apply mul_le_mul_of_nonneg_left _ (loss_nonneg ha)
  linarith only [h,hr,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2+rel A)]

lemma cost_pos (hA : 0 < A) : 0 ≤ cost A := mul_nonneg (loss_nonneg hA) (by norm_num)

lemma price15 (hb : 42 ≤ d.b) (hA : 15.16 ≤ A)
    (hv : v ≤ u) (hu : u ≤ A) :
    price d A v ≤ factor d * K A (k u) + cost A := by
  have ha : 0 < A := by linarith
  unfold price
  split
  · rename_i hv'
    have hm := K_mono ha (k_bounds hv').1 (k_mono hv) ((k_bounds (hv'.trans hv)).2.trans hu)
    exact add_le_add ((t16 d hb ha hv' (hv.trans hu)).trans
      (mul_le_mul_of_nonneg_left hm (factor_pos d))) (allowance15 hA hv' (hv.trans hu))
  · exact add_nonneg (mul_nonneg (factor_pos d) (K_pos ha _)) (cost_pos ha)

end SignedReflection.Reciprocal.Window.Small
