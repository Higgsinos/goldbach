import Chen.Estimates.Common.ReciprocalShiftKernel

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1400000
variable (d : Cell)

def base (x : ℝ) := x*(1-x)
def penalty (x : ℝ) := base x * (0.7 - (1-25/(12*106))*minor (1-x))

lemma int_unit {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Set.Ioc 0 1) :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma moment (j : ℕ) :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * x^j) = 1/(j+2:ℝ) - 1/(j+3:ℝ) := by
  have he : (fun x : ℝ => base x * x^j) = (fun x : ℝ => x^(j+1) - x^(j+2)) := by
    ext x
    simp [base,pow_succ]
    ring
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    ←intervalIntegral.integral_of_le zero_le_one, ←intervalIntegral.integral_of_le zero_le_one,
    integral_pow,integral_pow]
  norm_num
  ring

lemma baseline : (∫ x in Set.Ioc (0:ℝ) 1, base x) = 1/6 := by
  simpa using (show (∫ x in Set.Ioc (0:ℝ) 1, base x * x^0) = 1/6 by rw [moment]; norm_num)

lemma correction_moment :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * Cell.correction x) = 79/630 := by
  have he : (fun x => base x * Cell.correction x) = fun x =>
      base x*x^1 + base x*x^2/2 + base x*x^3/3 + base x*x^4/4 := by
    ext
    unfold Cell.correction
    ring
  have hb : Continuous base := by unfold base; fun_prop
  rw [he,integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_div,integral_div,integral_div,moment,moment,moment,moment]
  norm_num

lemma minor_moment : (∫ x in Set.Ioc (0:ℝ) 1, base x * minor (1-x)) = 79/630-0.675/110 := by
  have he : (fun x => base x * minor (1-x)) = fun x => base (1-x)*minor (1-x) := by
    ext x
    simp [base,mul_comm]
  rw [he,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => base x*minor x) 1,
    sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one]
  have hh : (fun x => base x*minor x) = fun x =>
      base x*Cell.correction x - 0.675 * (base x*x^8) := by
    ext
    unfold minor
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous Cell.correction := by unfold Cell.correction; fun_prop
  rw [hh,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    correction_moment,integral_const_mul,moment]
  norm_num

lemma penalty_cont : Continuous penalty := by unfold penalty base minor Cell.correction; fun_prop

lemma penalty_mean : (∫ x in Set.Ioc (0:ℝ) 1, penalty x) ≤ 0 := by
  have he : penalty = fun x => 0.7*base x - (1-25/(12*106))*(base x * minor (1-x)) := by
    ext
    unfold penalty
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous minor := by unfold minor Cell.correction; fun_prop
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_const_mul,integral_const_mul,baseline,minor_moment]
  norm_num

lemma avg_W : (∫ x in Set.Ioc (0:ℝ) 1, d.W x) ≤ (1-0.7/d.b)/6 := by
  have he : Set.EqOn d.W (fun x => base x - (base x * Cell.correction x)/d.b)
      (Set.Ioc 0 1) := by
    intro x hx
    simp only [Cell.W,Cell.w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),base]
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous Cell.correction := by unfold Cell.correction; fun_prop
  have h := d.bpos
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_sub (int_unit hb)
    (int_unit (by fun_prop)),integral_div,baseline,correction_moment]
  field_simp
  linarith

end SignedReflection.Reciprocal.Window
