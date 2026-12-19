import Chen.Estimates.Common.ReciprocalSections

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory
set_option maxHeartbeats 1200000
variable {A T t : ℝ}

def K (A v : ℝ) := if 0 ≤ v then 2 * log (1+v/A) / (2*A+v) else 0
def kernelBase (T t : ℝ) := (log (log t)-log (log T-log t))/log T

lemma kernel_pos (ha : 0 < A) (ht : t ∈ Set.Icc (exp A) (T / exp A)) :
    0 < t ∧ 0 < log t ∧ 0 < T ∧ 0 < log T ∧ 0 < log T-log t := by
  have h₁ := (exp_pos _).trans_le ht.1
  have h₂ := ha.trans_le ((le_log_iff_exp_le h₁).mpr ht.1)
  have h₃ := (mul_pos h₁ (exp_pos A)).trans_le ((le_div_iff₀ (exp_pos A)).mp ht.2)
  have h₄ := log_le_log h₁ ht.2
  rw [log_div h₃.ne' (exp_pos A).ne',log_exp] at h₄
  exact ⟨h₁,h₂,h₃,by linarith,by linarith⟩

lemma kernel_deriv (ha : 0 < A) (ht : t ∈ Set.Icc (exp A) (T / exp A)) :
    HasDerivAt (kernelBase T) (1/(t*log t*(log T-log t))) t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := kernel_pos ha ht
  have h := hasDerivAt_log h₁.ne'
  have h' := (hasDerivAt_const t (log T)).sub h
  unfold kernelBase
  convert ((h.log h₂.ne').sub (h'.log h₅.ne')).div_const (log T) using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

lemma kernel_integrable (ha : 0 < A) (T : ℝ) :
    IntegrableOn (fun t => 1/(t*log t*(log T-log t))) (Set.Ioc (exp A) (T / exp A)) := by
  have hc : ContinuousOn (fun t => 1/(t*log t*(log T-log t))) (Set.Icc (exp A) (T / exp A)) := by
    intro t ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := kernel_pos ha ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma kernel_eval (ha : 0 < A) (hT : 0 < T) :
    (∫ t in Set.Ioc (exp A) (T/exp A), 1/(t*log t*(log T-log t))) = K A (log T-2*A) := by
  have hiff : exp A ≤ T/exp A ↔ 0 ≤ log T-2*A := by
    rw [le_div_iff₀ (exp_pos A),←exp_add,←le_log_iff_exp_le hT]
    constructor <;> intro h <;> linarith
  by_cases h : exp A ≤ T/exp A
  · have h₀ := hiff.mp h
    have h₁ : 0 < log T-A := by linarith
    have h₂ : 0 < log T := by linarith
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun t => 1/(t*log t*(log T-log t))) (f := kernelBase T)
      (a := exp A) (b := T/exp A) (by
        rw [Set.uIcc_of_le h]
        exact fun t ht => kernel_deriv ha ht)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (kernel_integrable ha T))
    rw [intervalIntegral.integral_of_le h] at hi
    rw [hi,K,if_pos h₀,kernelBase,kernelBase,log_exp,
      log_div hT.ne' (exp_pos A).ne',log_exp,sub_sub_cancel,
      show 1+(log T-2*A)/A = (log T-A)/A by field_simp; ring,
      log_div h₁.ne' ha.ne',add_sub_cancel]
    ring
  · rw [Set.Ioc_eq_empty_of_le (not_le.mp h).le,setIntegral_empty,K,if_neg (mt hiff.mpr h)]

end SignedReflection.Reciprocal.Window
