import Chen.Estimates.Common.ReciprocalT16

noncomputable section
namespace SignedReflection.Reciprocal.Window.Small
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1600000

def penalty (x : ℝ) := base x * (0.7 - (1-25*x/(12*42))*minor (1-x))

lemma moment2 :
    (∫ x in Set.Ioc (0:ℝ) 1, base x * minor (1-x) * (1-x)) =
      1/20+1/60+1/126+1/224-0.675/132 := by
  have he : (fun x => base x * minor (1-x) * (1-x)) =
      fun x => base (1-x) * minor (1-x) * (1-x) := by
    ext x
    simp [base,mul_comm]
  rw [he,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => base x*minor x*x) 1,
    sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one]
  have hh : (fun x => base x * minor x * x) = fun x =>
      base x*x^2 + base x*x^3/2 + base x*x^4/3 + base x*x^5/4 - 0.675*(base x*x^9) := by
    ext
    unfold minor Cell.correction
    ring
  have hb : Continuous base := by unfold base; fun_prop
  rw [hh,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_add (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_div,integral_div,integral_div,integral_const_mul,moment,moment,moment,moment,moment]
  norm_num

lemma penalty_cont : Continuous penalty := by unfold penalty base minor Cell.correction; fun_prop

lemma penalty_mean : (∫ x in Set.Ioc (0:ℝ) 1, penalty x) ≤ 0 := by
  have he : penalty = fun x => 0.7*base x - (1-25/(12*42))*(base x * minor (1-x))
      - (25/(12*42))*(base x * minor (1-x) * (1-x)) := by
    ext
    unfold penalty
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous minor := by unfold minor Cell.correction; fun_prop
  rw [he,integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_sub (int_unit (by fun_prop)) (int_unit (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,baseline,minor_moment,moment2]
  norm_num

end SignedReflection.Reciprocal.Window.Small
