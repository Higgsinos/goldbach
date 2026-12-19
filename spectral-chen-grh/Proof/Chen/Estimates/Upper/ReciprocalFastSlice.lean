import Chen.Estimates.Common.ReciprocalTransfer

/-! Price of a whole affine branch of the corrected kernel. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window.Fast
open Real MeasureTheory
set_option maxHeartbeats 1400000
variable {A c k l r L : ℝ}

lemma K_cont (hA : 0 < A) : Continuous (K A) := by
  have he : K A = fun t => 2*log (1+max 0 t/A)/(2*A+max 0 t) := by
    ext t
    rw [K_max A t,K,ite_eq_left (le_max_left _ _)]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : 0 ≤ max 0 t := le_max_left _ _
  fun_prop (disch := positivity)

lemma log_lower (hl : 0 < l) (hr : 0 < r) : (r-l)/r ≤ log (r/l) := by
  have h := log_le_sub_one_of_pos (div_pos hl hr)
  rw [log_div hl.ne' hr.ne'] at h
  rw [log_div hr.ne' hl.ne',sub_div,div_self hr.ne']
  linarith only [h]

lemma affine_price (hA : 0 < A) (hl : 0 < l) (hlr : l < r)
    (hk : 0 ≤ k) (hc : k*r ≤ c) (hc' : c-k*l ≤ A)
    (hL : log (r/l) ≤ L) (hL' : L ≤ (r-l)/l) :
    (∫ t in Set.Ioc l r, K A (c-k*t)/t) ≤ L*K A (c-k*((r-l)/L)) := by
  have hr := hl.trans hlr
  have hlo := (log_lower hl hr).trans hL
  have hp := (div_pos (sub_pos.mpr hlr) hr).trans_le hlo
  have hu : (r-l)/L ≤ r := (div_le_iff₀ hp).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hlo)
  have hv : l ≤ (r-l)/L := (le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hl).mp hL')
  let u := c-k*((r-l)/L)
  have h₁ : 0 ≤ u := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hk).trans hc)
  have h₂ : u ≤ A := le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hv hk)) hc'
  let m := slope A u
  let b := K A u + m*(c-u)
  have hm : 0 ≤ m := slope_pos hA h₁ h₂
  have hb : 0 ≤ b := add_nonneg (K_pos hA _) (mul_nonneg hm (by
    unfold u
    rw [sub_sub_cancel]
    exact mul_nonneg hk (div_nonneg (sub_nonneg.mpr hlr.le) hp.le)))
  have hmain := int_div (b := r) hl (show Continuous (fun t : ℝ => K A (c-k*t)) from
    (K_cont hA).comp (by fun_prop))
  have hi := int_div (b := r) hl (show Continuous (fun _ : ℝ => b) from continuous_const)
  have hj : IntegrableOn (fun _ => m*k) (Set.Ioc l r) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh : (∫ t in Set.Ioc l r, K A (c-k*t)/t) ≤ ∫ t in Set.Ioc l r, b/t-m*k := by
    apply setIntegral_mono_on hmain (hi.sub hj) measurableSet_Ioc
    intro t ht
    have ht₀ := hl.trans ht.1
    have ht₁ := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 hk).trans hc)
    change K A (c-k*t)/t ≤ b/t-m*k
    rw [div_le_iff₀ ht₀,sub_mul,div_mul_cancel₀ _ ht₀.ne']
    unfold b m
    linarith only [tangent hA h₁ h₂ ht₁]
  rw [integral_sub hi hj,int_const_div hl hlr.le,setIntegral_const,Real.volume_real_Ioc_of_le hlr.le,
    smul_eq_mul] at hh
  refine hh.trans ((sub_le_sub (mul_le_mul_of_nonneg_left hL hb) le_rfl).trans ?_)
  change b*L-(r-l)*(m*k) ≤ L*K A u
  have he : (c-u)*L = k*(r-l) := by
    unfold u
    rw [sub_sub_cancel,mul_assoc,div_mul_cancel₀ _ hp.ne']
  unfold b
  linarith only [congrArg (m * ·) he]

end SignedReflection.Reciprocal.Window.Fast
