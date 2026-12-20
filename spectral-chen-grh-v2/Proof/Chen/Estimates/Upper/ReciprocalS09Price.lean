import Chen.Estimates.Common.ReciprocalT16

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1000000
variable (d : Cell) {A v u : ℝ}

def factor := (1-0.7/d.b)/6
def delta : ℝ := 1/1000000
def deltaCost (A : ℝ) := 3 * 8 * delta/(27*A)

lemma scale35 : 52000000 ≤ exp (35.8/2) := by
  have h := add_one_le_exp (35.8/2 - 25 * log 2)
  rw [exp_sub,← show (↑(25:ℕ):ℝ) = 25 by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at h
  push_cast at h
  linarith only [h,log_two_lt_d9]

lemma rel35 (hA : 35.8 ≤ A) : rel A ≤ delta := by
  apply (rel_decreasing (by norm_num) hA).trans
  rw [rel,delta,neg_div,exp_neg]
  field_simp
  linarith only [scale35]

lemma loss35 (hA : 35.8 ≤ A) : loss A * 3 ≤ deltaCost A := by
  have ha : 0 < A := by linarith
  have hs := scale35.trans (exp_le_exp.mpr (by linarith : 35.8/2 ≤ A/2))
  rw [loss,deltaCost,delta,sqrt_exp]
  field_simp
  linarith only [hs]

lemma allowance35 (hA : 35.8 ≤ A) (hv : 0 ≤ v) (hv' : v ≤ A) :
    loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) ≤ deltaCost A := by
  have ha : 0 < A := by linarith
  have hl : log (1+v/A) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+v/A),(div_le_one ha).mpr hv']
  have hr := rel35 hA
  have hp : 0 ≤ rel A := by unfold rel; positivity
  have h : 2*rel A/A ≤ 1/100 := by
    rw [div_le_iff₀ ha]
    unfold delta at hr
    linarith
  apply le_trans _ (loss35 hA)
  apply mul_le_mul_of_nonneg_left _ (loss_nonneg ha)
  unfold delta at hr
  linarith only [h,hr,mul_le_of_le_one_right (by linarith : 0 ≤ 2+rel A) hl]

lemma factor_pos : 0 ≤ factor d := by
  unfold factor
  apply div_nonneg _ (by norm_num)
  rw [sub_nonneg, div_le_one d.bpos]
  linarith only [d.bmin]

lemma deltaCost_pos (hA : 0 < A) : 0 ≤ deltaCost A := by unfold deltaCost delta; positivity

lemma price35 (hb : 106 ≤ d.b) (hA : 35.8 ≤ A)
    (hv : v ≤ u) (hu : u ≤ A) :
    price d A v ≤ factor d * K A (k u) + deltaCost A := by
  have ha : 0 < A := by linarith
  unfold price
  split
  · rename_i hv'
    have hm := K_mono ha (k_bounds hv').1 (k_mono hv) ((k_bounds (hv'.trans hv)).2.trans hu)
    exact add_le_add ((t16 d hb ha hv' (hv.trans hu)).trans
      (mul_le_mul_of_nonneg_left hm (factor_pos d))) (allowance35 hA hv' (hv.trans hu))
  · exact add_nonneg (mul_nonneg (factor_pos d) (K_pos ha _)) (deltaCost_pos ha)

end SignedReflection.Reciprocal.Window
