import Chen.Estimates.Common.ReciprocalTriangle
import Chen.Estimates.Common.ReciprocalLogKernel
import SpectralChen.Reflection.GlobalOrderedReflection

/-! Formula (T4) for the actual finite ordered reflection. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets MeasureTheory SpectralChen.Intervals.Rows.Ordered Finset
set_option maxHeartbeats 1300000
variable (d : Cell) {A a X x : ℝ}

def I (A v : ℝ) := ∫ x in Set.Ioc (0:ℝ) 1, d.W x * K A (v+log x)

def price (A v : ℝ) := if 0 ≤ v then I d A v +
  loss A * ((2+rel A)*log (1+v/A)+2*rel A/A) else 0

lemma in_t (ha : 0 < a) (hX : 0 < X) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (∫ t in Set.Ioc a (X/a), triangle d a X t x) =
      ∫ t in Set.Ioc a (X*x/a), line d a X t x := by
  have he : (fun t => triangle d a X t x) =
      (Set.Iic (X*x/a)).indicator (fun t => line d a X t x) := by
    ext t
    simp [triangle,Set.indicator,le_div_iff₀ ha,mul_comm a t]
  have hh := div_le_div_of_nonneg_right (mul_le_of_le_one_right hX.le hx.2) ha.le
  rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr hh]

lemma eval_slice (hA : 0 < A) (hX : 0 < X) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (∫ t in Set.Ioc (exp A) (X/exp A), triangle d (exp A) X t x) =
      d.W x * K A (log X - 2*A + log x) := by
  have ha := exp_pos A
  have hT := mul_pos hX hx.1
  rw [in_t d ha hX hx,show log X-2*A+log x = log (X*x)-2*A by
    rw [log_mul hX.ne' hx.1.ne']; ring,←kernel_eval hA hT,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hp := ha.trans ht.1
  have h₀ : exp A ≤ X*x/t := (le_div_iff₀ hp).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ ha).mp ht.2)
  simp only [line,max_eq_right h₀,log_div hT.ne' hp.ne',←mul_div_assoc,mul_one]

lemma main_eq (hA : 0 < A) (hX : 0 < X) : main d A X = X*I d A (log X-2*A) := by
  have ha := one_lt_exp_iff.mpr hA
  have hs := integral_integral_swap (triangle_integrable d ha X)
  unfold main I
  rw [setIntegral_congr_fun measurableSet_Ioc (show Set.EqOn
    (fun t => U d (exp A) (X/exp A) X t / log t)
    (fun t => X * ∫ x in Set.Ioc (0:ℝ) 1, triangle d (exp A) X t x)
    (Set.Ioc (exp A) (X/exp A)) from fun _ ht => slice d hX ha ht)]
  rw [integral_const_mul,hs]
  exact congrArg (X * ·) (setIntegral_congr_fun measurableSet_Ioc fun _ hx => eval_slice d hA hX hx)

theorem t4 (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) (hX : 0 < X) :
    pair d X ≤ X * price d A (log X - 2*A) := by
  have ha : 0 < A := by linarith
  have hi : exp A * exp A ≤ X ↔ 0 ≤ log X - 2*A := by
    rw [←exp_add,←le_log_iff_exp_le hX]
    constructor <;> intro h <;> linarith
  by_cases hx : exp A * exp A ≤ X
  · have he : log (X/exp A)/A = 1+(log X-2*A)/A := by
      rw [log_div hX.ne' (exp_pos A).ne',log_exp]
      field_simp
      ring
    have h := pair_bound d g hh hA hl hb hx
    rw [main_eq d ha hX,allowance,he,←mul_add] at h
    rw [price,ite_eq_left (hi.mp hx)]
    exact h
  · rw [pair_empty d hA hX (not_le.mp hx).le,price,ite_eq_right (mt hi.mpr hx),mul_zero]

theorem finite_main (g : GRH) (hh : d.h = 1/64) (hA : A = d.Y-d.h)
    (hl : 15.16 ≤ A) (hb : 42 ≤ d.b) {N : ℕ} (hN : 0 < N) :
    d.L N (fun _ => 1) ≤ N/6 * (3*d.b/2 * ∑ q ∈ d.short N,
      price d A (log N - log q - 2*A) / q) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := d.bpos
  rw [d.L_eq,show (N:ℝ)/6 * (3*d.b/2 * ∑ q ∈ d.short N,
      price d A (log N - log q - 2*A) / q) =
      d.b/4 * ((N:ℝ)*∑ q ∈ d.short N, price d A (log N - log q - 2*A) / q) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hq₀ := (mem_filter.mp hq).2.1.pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq₀
  have hh₁ := t4 d g hh hA hl hb (div_pos hn hq')
  rw [log_div hn.ne' hq'.ne',div_mul_eq_mul_div,mul_div_assoc] at hh₁
  apply le_trans _ hh₁
  unfold pair
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro s hs
  push_cast
  rw [mul_one,div_div_eq_mul_div,show (q:ℝ)*r*s = r*s*q by ring]

end SignedReflection.Reciprocal.Window
