import Chen.Estimates.Common.ReciprocalDerivativeBounds

/-! Upper shoulder in ordinary coordinates, so both pieces have polynomial numerators. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Targets Real SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1000000

variable (d : Cell) {a b t X A : ℝ}

def ramp (a t : ℝ) := 64/a * (t-a)
def T (a X t : ℝ) := ramp a t * F d X t
def DT (a X t : ℝ) := 64/a * F d X t + ramp a t * D d X t
def HT (a X t : ℝ) := 2*(64/a) * D d X t + ramp a t * H d X t

lemma ramp_range (ha : 0 < a) (ht : a ≤ t) (ht' : t ≤ 65*a/64) :
    0 ≤ ramp a t ∧ ramp a t ≤ 1 := by
  unfold ramp
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ht), ?_⟩
  field_simp
  linarith

lemma ramp_smooth (hX : 0 < X) (ha : 1 < a) :
    Smooth a b (T d a X) (DT d a X) (HT d a X) := by
  have h : Smooth a b _ _ _ := smoothF d hX ha
  have hr : ∀ t, HasDerivAt (ramp a) (64/a) t := fun t => by
    unfold ramp
    simpa using (((hasDerivAt_id' t).sub_const a).const_mul (64/a))
  refine ⟨fun t ht => (hr t).fun_mul (h.d1 t ht),?_,?_⟩
  · intro t ht
    convert ((h.d1 t ht).const_mul (64/a)).add ((hr t).mul (h.d2 t ht)) using 1
    all_goals first | rfl | (simp [HT,DT,funext_iff]; ring)
  · exact (continuousOn_const.mul h.mid).add
      ((show ContinuousOn (ramp a) (Set.Icc a b) by unfold ramp; fun_prop).mul h.cont)

lemma ramp_cap (ht : Good d A X t) (ht' : t ≤ 65*exp A/64) :
    |HT d (exp A) X t| * t^2 ≤ 148/A := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have ht₀ := ha.trans_le ht.time
  obtain ⟨hr,hr'⟩ := ramp_range ha ht.time ht'
  have h₁ : |2*(64/exp A) * D d X t| * t^2 ≤ 145/A := by
    rw [abs_mul,abs_of_pos (show 0 < 2 * (64/exp A) by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D_cap d ht) (by positivity : 0 ≤ 2 * (64/exp A))) (sq_nonneg t))
    field_simp
    linarith only [mul_le_mul ht.stop ht' ht₀.le hx.le,mul_pos ha hx]
  have h₂ : |ramp (exp A) t * H d X t| * t^2 ≤ 2.5/A := by
    rw [abs_mul,abs_of_nonneg hr,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hr').trans (H_cap d ht)
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg t))
  rw [add_mul]
  apply (add_le_add h₁ h₂).trans
  field_simp
  norm_num

def budget (A X : ℝ) := 0.0521 * X / (A * √(exp A))

lemma budget_pos (hA : 0 < A) (hX : 0 < X) : 0 < budget A X := by
  unfold budget
  positivity

lemma F_zero (hx : 0 < X) : F d X X = 0 := by simp [F,P,div_self hx.ne']

lemma edge_F (g : GRH) (ht : Good d A X t) (ht' : t ≤ 65*exp A/64) :
    |64 / exp A * F d X t * (first t - t^2/2)| ≤ 65*(4/27)*budget A X := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have ht₀ := ha.trans_le ht.time
  obtain ⟨hf,hf'⟩ := F_cap d ht
  have he := first_sharp g ha (by rw [log_exp]; exact ht.left) ht.time
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 64 / exp A * F d X t)]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 64 / exp A * F d X t))
  have h := mul_le_mul hf' ht' ht₀.le (show 0 ≤ 4/27*X/A by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hA] at h
  unfold budget
  field_simp
  linarith only [h]

lemma edge_D (g : GRH) (ht : Good d A X X) :
    |D d X X * (first X - X^2/2)| ≤ 1.1 * budget A X := by
  have ha := exp_pos A
  have hA := ht.gtA
  have hx := ht.ltX
  have he := first_sharp g ha (by rw [log_exp]; exact ht.left) ht.time
  rw [abs_mul]
  apply le_trans (mul_le_mul (D_cap d ht) he (abs_nonneg _) (by positivity))
  unfold budget
  field_simp
  exact le_rfl

end SignedReflection.Reciprocal.Window
