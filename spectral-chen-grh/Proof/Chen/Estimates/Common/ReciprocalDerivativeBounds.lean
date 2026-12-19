import Chen.Estimates.Common.ReciprocalDerivatives
import Chen.Estimates.Common.ReciprocalTwice

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real SpectralChen.Intervals.Rows.Ordered

variable (d : Cell) {a b t X A : ℝ}
set_option maxHeartbeats 900000

lemma smoothF (hX : 0 < X) (ha : 1 < a) :
    Smooth a b (F d X) (D d X) (H d X) := by
  refine ⟨fun _ ht => derivF _ hX (ha.trans_le ht.1),
    fun _ ht => derivD _ hX (ha.trans_le ht.1),?_⟩
  intro t ht
  have ht' := ha.trans_le ht.1
  have h₀ : 0 < t := by linarith
  have hl := log_pos ht'
  have hb := d.bpos
  apply ContinuousAt.continuousWithinAt
  unfold H P P1 P2 R R1 R2 SpectralChen.Intervals.Rows.Ordered.Cell.correction
  fun_prop (disch := positivity)

structure Good (d : Cell) (A X t : ℝ) : Prop where
  left : 15.16 ≤ A
  cap : 42 ≤ d.b
  time : exp A ≤ t
  stop : t ≤ X

lemma Good.gt {d : Cell} (h : Good d A X t) : 1 < t :=
  (one_lt_exp_iff.mpr (by linarith only [h.left] : 0 < A)).trans_le h.time
lemma Good.ltX {d : Cell} (h : Good d A X t) : 0 < X :=
  (exp_pos _).trans_le (h.time.trans h.stop)
lemma Good.gtA {d : Cell} (h : Good d A X t) : 0 < A := by linarith only [h.left]
lemma Good.log {d : Cell} (h : Good d A X t) : A ≤ Real.log t :=
  (le_log_iff_exp_le ((exp_pos _).trans_le h.time)).mpr h.time
lemma Good.unit {d : Cell} (h : Good d A X t) : 0 ≤ t/X ∧ t/X ≤ 1 :=
  ⟨div_nonneg ((exp_pos _).le.trans h.time) h.ltX.le,(div_le_one h.ltX).mpr h.stop⟩

lemma F_cap (ht : Good d A X t) : 0 ≤ F d X t ∧ t * F d X t ≤ (4/27)*X/A := by
  have hp := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have h₁ := (div_le_div_of_nonneg_left hp.1 ha ht.log)
  refine ⟨div_nonneg hp.1 h₀.le, (mul_le_mul_of_nonneg_left h₁ ((exp_pos _).le.trans ht.time)).trans ?_⟩
  have h₂ := hp.2.2.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hx] at h₂
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₂ ha.le

lemma D_cap (ht : Good d A X t) : |D d X t| ≤ 1.1/(X*A) := by
  obtain ⟨h,hp,_,hd,_⟩ := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have ht' : 0 < t := (exp_pos _).trans_le ht.time
  unfold D
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_div,abs_of_nonneg h,abs_of_pos hx,abs_of_pos h₀,
    abs_of_pos (by positivity : 0 < t*log t^2)]
  have h₂ : |P1 d (t/X)| / X / log t ≤ 1.025 / (X*A) := by
    field_simp
    linarith only [mul_le_mul hd ht.log ha.le (by norm_num)]
  have h₃ : P d (t/X)/(t*log t^2) ≤ 1/(15*X*A) := by
    apply (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ t*log t^2)).trans
    field_simp
    linarith only [mul_le_mul (show 15 ≤ log t by linarith only [ht.left,ht.log]) ht.log ha.le h₀.le]
  apply (add_le_add h₂ h₃).trans
  field_simp
  norm_num

lemma H_cap (ht : Good d A X t) : |H d X t| * t^2 ≤ 2.5/A := by
  obtain ⟨h,hp,_,hd,hd'⟩ := P_bounds d ht.cap ht.unit.1 ht.unit.2
  have h₀ := log_pos ht.gt
  have hx := ht.ltX
  have ha := ht.gtA
  have ht' : 0 < t := (exp_pos _).trans_le ht.time
  have hl : 15 ≤ log t := by linarith only [ht.log,ht.left]
  have h₁ : |P2 d (t/X) / X^2 / log t| * t^2 ≤ 2.25 / log t := by
    rw [abs_div,abs_div,abs_of_pos h₀,abs_of_pos (by positivity : 0 < X^2)]
    field_simp
    gcongr
    · exact ht.stop
  have h₂ : |2 * P1 d (t/X) / (X*t*log t^2)| * t^2 ≤ 2.05/log t^2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0 < X*t*log t^2)]
    field_simp
    linarith only [mul_le_mul hd ht.stop ht'.le (by norm_num)]
  have h₃ : |P d (t/X)*(log t+2)/(t^2*log t^3)| * t^2 ≤ (log t+2)/log t^3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ P d (t/X)*(log t+2)/(t^2*log t^3))]
    field_simp
    exact hp.trans ht.unit.2
  have h₄ : 2.25/log t + 2.05/log t^2 + (log t+2)/log t^3 ≤ 2.5/log t := by
    field_simp
    nlinarith only [hl,sq_nonneg (log t-15)]
  unfold H
  apply le_trans _ (h₄.trans (div_le_div_of_nonneg_left (by norm_num) ha ht.log))
  apply le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_sub _ _) _)) (sq_nonneg t))
  linarith only [h₁,h₂,h₃]

end SignedReflection.Reciprocal.Window
