import Chen.Estimates.Common.ReciprocalT16
import SpectralChen.Transfer.GlobalResolventExpTable

/-! A direct two-chord lower bound on the logarithmic displacement. The
weighted principal price then follows from the tangent of the same kernel.
Only positive integrals of explicit elementary functions occur. -/
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)

open Set

def truncated (v x : ℝ) := min v (-log x)
def meanChords (v : ℝ) := min (0.758*v/1.5) (min (0.687+(0.142/3)*v) 0.829)

theorem truncated_nonneg {v x : ℝ} (hv : 0≤ v) (hx : x∈Ioc (0:ℝ) 1) : 0≤ truncated v x :=
  le_min hv (neg_nonneg.mpr (log_nonpos hx.1.le hx.2))

theorem truncated_integrable (v : ℝ) (hv : 0≤ v) : IntegrableOn (fun x=>base x*truncated v x) (Ioc (0:ℝ) 1) := by
  apply Integrable.mono' (int_unit (show Continuous (fun x=>base x*v) from (by unfold base; fun_prop)))
  · have hb : Measurable base := (show Continuous base by unfold base; fun_prop).measurable
    have ht : Measurable (truncated v) := by unfold truncated; fun_prop
    exact (hb.mul ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hb : 0≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb (truncated_nonneg hv hx))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hb

def antiBase (x : ℝ) := x^2/2-x^3/3

def antiLog (x : ℝ) := -antiBase x*log x+x^2/4-x^3/9

theorem antiBase_deriv (x : ℝ) : HasDerivAt antiBase (base x) x := by
  unfold antiBase base
  convert (((hasDerivAt_id x).pow 2).div_const 2).sub (((hasDerivAt_id x).pow 3).div_const 3) using 1
  · funext t; simp [Pi.pow_apply,id_eq] <;> ring
  · simp [id_eq]; ring

theorem antiLog_deriv {x : ℝ} (hx : 0< x) : HasDerivAt antiLog (base x*(-log x)) x := by
  unfold antiLog
  convert (((antiBase_deriv x).neg.mul (hasDerivAt_log hx.ne')).add (((hasDerivAt_id x).pow 2).div_const 4)).sub
    (((hasDerivAt_id x).pow 3).div_const 9) using 1
  · funext t; simp [Pi.pow_apply,id_eq]
  · unfold base antiBase
    simp only [id_eq]
    field_simp [hx.ne']
    simp only [Pi.neg_apply]
    ring

theorem truncated_mean {v : ℝ} (hv : 0≤ v) :
    6*(∫ x in Ioc (0:ℝ) 1,base x*truncated v x)=5/6-1.5*exp (-2*v)+(2/3)*exp (-3*v) := by
  let t:=exp (-v)
  have ht : 0< t := exp_pos _
  have ht1 : t≤1 := exp_le_one_iff.mpr (by linarith)
  have he₁ : EqOn (fun x=>base x*truncated v x) (fun x=>base x*v) (Ioc 0 t) := by
    intro x hx
    have hl := log_le_log hx.1 hx.2
    change log x≤ log (exp (-v)) at hl
    rw [log_exp] at hl
    simp [truncated,min_eq_left (by linarith : v≤ -log x)]
  have he₂ : EqOn (fun x=>base x*truncated v x) (fun x=>base x*(-log x)) (Ioc t 1) := by
    intro x hx
    have hl := log_le_log ht hx.1.le
    change log (exp (-v))≤ log x at hl
    rw [log_exp] at hl
    simp [truncated,min_eq_right (by linarith : -log x≤ v)]
  have hs : Ioc (0:ℝ) 1=Ioc 0 t∪Ioc t 1 := by
    ext x
    simp only [Set.mem_Ioc,Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt x t with h'|h'
      · exact Or.inl ⟨h.1,h'⟩
      · exact Or.inr ⟨h',h.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ht1⟩
      · exact ⟨ht.trans h.1,h.2⟩
  have hdis : Disjoint (Ioc (0:ℝ) t) (Ioc t 1) := by
    rw [Set.disjoint_left]; intro x hx hy; exact (not_lt_of_ge hx.2) hy.1
  have hi := truncated_integrable v hv
  have hi₁ : IntegrableOn (fun x=>base x*truncated v x) (Ioc 0 t) := hi.mono_set (Ioc_subset_Ioc_right ht1)
  have hi₂ : IntegrableOn (fun x=>base x*truncated v x) (Ioc t 1) := hi.mono_set (Ioc_subset_Ioc_left ht.le)
  rw [hs,setIntegral_union hdis measurableSet_Ioc hi₁ hi₂,setIntegral_congr_fun measurableSet_Ioc he₁,
    setIntegral_congr_fun measurableSet_Ioc he₂,integral_mul_const,←intervalIntegral.integral_of_le ht.le,
    ←intervalIntegral.integral_of_le ht1]
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=antiBase) (a:=0) (b:=t)
      (fun x hx=>antiBase_deriv x) ((show Continuous base by unfold base; fun_prop).intervalIntegrable _ _)
  have hc : ContinuousOn (fun x=>base x*(-log x)) (Icc t 1) := by
    have hb : Continuous base := by unfold base; fun_prop
    apply hb.continuousOn.mul
    apply ContinuousOn.neg
    intro x hx
    exact (continuousAt_log (ht.trans_le hx.1).ne').continuousWithinAt
  have hi' : IntervalIntegrable (fun x=>base x*(-log x)) volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht1).mpr (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hl:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=antiLog) (f':=fun x=>base x*(-log x)) (a:=t) (b:=1)
    (fun x hx=>by rw [uIcc_of_le ht1] at hx; exact antiLog_deriv (ht.trans_le hx.1)) hi'
  rw [hb,hl]
  have hlog : log t= -v := log_exp _
  have he (n : ℕ) : t^n=exp (-(n:ℝ)*v) := by
    unfold t
    rw [←exp_nat_mul,show (n:ℝ)*(-v)=-(n:ℝ)*v by ring]
  unfold antiLog antiBase
  rw [hlog,log_one]
  norm_num
  rw [he 2,he 3]
  ring

theorem meanChords_nonneg {v : ℝ} (hv : 0≤ v) : 0≤ meanChords v := by unfold meanChords; exact le_min (by positivity) (le_min (by positivity) (by norm_num))

theorem meanChords_le_v {v : ℝ} (hv : 0≤ v) : meanChords v≤ v := by
  unfold meanChords
  refine (min_le_left _ _).trans ?_
  rw [show 0.758*v/1.5=(0.758/1.5)*v by ring]
  exact mul_le_of_le_one_left hv (by norm_num)

theorem mean_endpoint (v : ℝ) (hv : v=1.5∨v=3) :
    (if v=1.5 then 0.758 else 0.829)≤6*(∫ x in Ioc (0:ℝ) 1,base x*truncated v x) := by
  rw [truncated_mean (by rcases hv with rfl|rfl <;> norm_num)]
  rcases hv with rfl|rfl
  · have hcheck : 1000000*prec≤49788*lower 3 1 := by decide +kernel
    have hh := inverse_bound (a:=3) (b:=1) (x:=49788) (y:=1000000) (by decide) hcheck
    norm_num at hh
    norm_num
    linarith only [hh,exp_pos (-3*1.5)]
  · have hcheck : 1000000*prec≤2479*lower 6 1 := by decide +kernel
    have hh := inverse_bound (a:=6) (b:=1) (x:=2479) (y:=1000000) (by decide) hcheck
    norm_num at hh
    norm_num
    linarith only [hh,exp_pos (-9:ℝ)]

theorem meanChords_lower {v : ℝ} (hv : 0≤ v) :
    meanChords v≤6*(∫ x in Ioc (0:ℝ) 1,base x*truncated v x) := by
  have h15 : 0.758≤6*(∫ x in Ioc (0:ℝ) 1,base x*truncated 1.5 x) := by
    simpa using mean_endpoint 1.5 (Or.inl rfl)
  have h3 : 0.829≤6*(∫ x in Ioc (0:ℝ) 1,base x*truncated 3 x) := by
    have h:=mean_endpoint 3 (Or.inr rfl)
    norm_num at h ⊢
    exact h
  have hi:=truncated_integrable v hv
  have hi15:=truncated_integrable 1.5 (by norm_num)
  have hi3:=truncated_integrable 3 (by norm_num)
  by_cases hsmall : v≤1.5
  · let a:=v/1.5
    have ha : 0≤ a := by unfold a; positivity
    have ha1 : a≤1 := (div_le_one (by norm_num : (0:ℝ)<1.5)).mpr hsmall
    have hle : (∫ x in Ioc (0:ℝ) 1,a*(base x*truncated 1.5 x))≤∫ x in Ioc (0:ℝ) 1,base x*truncated v x := by
      apply integral_mono_ae (hi15.const_mul a) hi
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      have hb : 0≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
      have hu : 0≤ truncated 1.5 x := truncated_nonneg (by norm_num) hx
      have hh : a*truncated 1.5 x≤ truncated v x := by
        apply le_min
        · have h:=mul_le_mul_of_nonneg_left (min_le_left (1.5:ℝ) (-log x)) ha
          change a*min 1.5 (-log x)≤v
          exact h.trans_eq (by unfold a; ring)
        · exact (mul_le_of_le_one_left hu ha1).trans (min_le_right _ _)
      nlinarith only [mul_le_mul_of_nonneg_left hh hb]
    rw [integral_const_mul] at hle
    have hp:=mul_le_mul_of_nonneg_left h15 ha
    unfold meanChords
    refine (min_le_left _ _).trans ?_
    rw [show 0.758*v/1.5=a*0.758 by unfold a; ring]
    exact hp.trans (by nlinarith only [hle])
  · by_cases hmid : v≤3
    · let a:ℝ:=(3-v)/1.5
      let b:ℝ:=(v-1.5)/1.5
      have ha : 0≤ a := by unfold a; exact div_nonneg (sub_nonneg.mpr hmid) (by norm_num)
      have hb : 0≤ b := by unfold b; exact div_nonneg (sub_nonneg.mpr (le_of_not_ge hsmall)) (by norm_num)
      have hab : a+b=1 := by unfold a b; ring
      have hvab : a*1.5+b*3=v := by unfold a b; ring
      have hle : (∫ x in Ioc (0:ℝ) 1,a*(base x*truncated 1.5 x)+b*(base x*truncated 3 x))≤∫ x in Ioc (0:ℝ) 1,base x*truncated v x := by
        apply integral_mono_ae ((hi15.const_mul a).add (hi3.const_mul b)) hi
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
        have hx0 : 0≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
        have hh : a*truncated 1.5 x+b*truncated 3 x ≤ truncated v x := by
          unfold truncated
          apply le_min
          · linarith only [mul_le_mul_of_nonneg_left (min_le_left (1.5:ℝ) (-log x)) ha,
              mul_le_mul_of_nonneg_left (min_le_left (3:ℝ) (-log x)) hb,hvab]
          · have h:=mul_le_mul_of_nonneg_left (min_le_right (1.5:ℝ) (-log x)) ha
            have h':=mul_le_mul_of_nonneg_left (min_le_right (3:ℝ) (-log x)) hb
            nlinarith only [h,h',congrArg (fun z=>z*(-log x)) hab]
        change a*(base x*truncated 1.5 x)+b*(base x*truncated 3 x)≤base x*truncated v x
        nlinarith only [mul_le_mul_of_nonneg_left hh hx0]
      rw [integral_add (hi15.const_mul a) (hi3.const_mul b),integral_const_mul,integral_const_mul] at hle
      have h1:=mul_le_mul_of_nonneg_left h15 ha
      have h2:=mul_le_mul_of_nonneg_left h3 hb
      unfold meanChords
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [show 0.687+0.142/3*v=a*0.758+b*0.829 by unfold a b; ring]
      exact (add_le_add h1 h2).trans (by nlinarith only [hle])
    · have hle : (∫ x in Ioc (0:ℝ) 1,base x*truncated 3 x)≤∫ x in Ioc (0:ℝ) 1,base x*truncated v x := by
        apply integral_mono_ae hi3 hi
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
        have hx0 : 0≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
        exact mul_le_mul_of_nonneg_left (min_le_min (le_of_not_ge hmid) le_rfl) hx0
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith only [h3,hle]))

open SpectralChen.Intervals.Rows.Ordered.Cell

def windowMass (b : ℝ) : ℝ := 1/6-79/(630*b)
def shrink (b : ℝ) : ℝ := (1-25/(12*b))/(1-79/(105*b))
def shiftedArg (b v : ℝ) : ℝ := v-shrink b*meanChords v

theorem windowMass_eq (d : Cell) : (∫ x in Ioc (0:ℝ) 1,d.W x)=windowMass d.b := by
  have he : EqOn d.W (fun x=>base x-(base x*Cell.correction x)/d.b) (Ioc 0 1) := by
    intro x hx
    simp only [Cell.W,Cell.w,ite_eq_left (show 0≤ x ∧ x≤1 from ⟨hx.1.le,hx.2⟩),base]
    ring
  have hb : Continuous base := by unfold base; fun_prop
  have hc : Continuous Cell.correction := by unfold Cell.correction; fun_prop
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_sub (int_unit hb) (int_unit (by fun_prop)),
    integral_div,baseline,correction_moment]
  unfold windowMass
  ring

theorem shrink_bounds {b : ℝ} (hb : 42≤ b) : 0≤ shrink b ∧ shrink b≤1 := by
  unfold shrink
  have h1 : 0≤1-25/(12*b) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have h2 : 0<1-79/(105*b) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  refine ⟨div_nonneg h1 h2.le,(div_le_one h2).mpr ?_⟩
  rw [sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem shiftedArg_bounds {b v : ℝ} (hb : 42≤ b) (hv : 0≤ v) :
    0≤ shiftedArg b v ∧ shiftedArg b v≤ v := by
  obtain ⟨h1,h2⟩:=shrink_bounds hb
  have hm:=meanChords_nonneg hv
  unfold shiftedArg
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hm h2).trans (meanChords_le_v hv)),
    sub_le_self _ (mul_nonneg h1 hm)⟩

theorem window_lower42 (d : Cell) (hb : 42≤ d.b) {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
    (1-25/(12*d.b))*base x≤ d.W x := by
  have h₀ : 0 ≤ base x := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
  have h₁ : Cell.correction x≤25/12 := by
    unfold Cell.correction
    linarith only [hx.2,pow_le_one₀ hx.1.le hx.2 (n:=2),pow_le_one₀ hx.1.le hx.2 (n:=3),pow_le_one₀ hx.1.le hx.2 (n:=4)]
  rw [Cell.W,Cell.w,ite_eq_left ⟨hx.1.le,hx.2⟩,mul_comm]
  apply mul_le_mul_of_nonneg_left _ h₀
  rw [sub_le_sub_iff_left,div_le_iff₀ d.bpos]
  field_simp [d.bpos.ne']
  linarith

theorem window_truncated_integrable (d : Cell) (v : ℝ) (hv : 0≤ v) :
    IntegrableOn (fun x=>d.W x*truncated v x) (Ioc (0:ℝ) 1) := by
  apply Integrable.mono' (int_unit ((continuous_W d).mul continuous_const))
  · exact ((continuous_W d).measurable.mul (by unfold truncated; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.W_bounds x).1 (truncated_nonneg hv hx))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (d.W_bounds x).1

theorem middle_principal_shift (d : Cell) {A v : ℝ} (hb : 42≤ d.b) (hA : 0< A) (hv : 0≤ v) (hvA : v≤ A) :
    I d A v≤ windowMass d.b*K A (shiftedArg d.b v) := by
  let k:=shiftedArg d.b v
  let C:=1-25/(12*d.b)
  have hC : 0≤ C := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hk:=shiftedArg_bounds hb hv
  have hs:=slope_pos hA hk.1 (hk.2.trans hvA)
  have hu:=window_truncated_integrable d v hv
  have hvw : IntegrableOn (fun x=>d.W x*(v-k)) (Ioc (0:ℝ) 1) := int_unit ((continuous_W d).mul continuous_const)
  have hw := int_unit (continuous_W d)
  have htr : C*(∫ x in Ioc (0:ℝ) 1,base x*truncated v x) ≤ ∫ x in Ioc (0:ℝ) 1,d.W x*truncated v x := by
    rw [←integral_const_mul]
    apply integral_mono_ae ((truncated_integrable v hv).const_mul C) hu
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    nlinarith only [mul_le_mul_of_nonneg_right (window_lower42 d hb hx) (truncated_nonneg hv hx)]
  have hmean : (v-k)*windowMass d.b ≤∫ x in Ioc (0:ℝ) 1,d.W x*truncated v x := by
    have h :=mul_le_mul_of_nonneg_left (meanChords_lower hv) hC
    have he : (v-k)*windowMass d.b=C*meanChords v/6 := by
      have hden : 1-79/(105*d.b)≠0 := by
        have h : 79/(105*d.b)<1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      have hm : v-k=shrink d.b*meanChords v := by unfold k shiftedArg; ring
      have hw : windowMass d.b=(1-79/(105*d.b))/6 := by unfold windowMass; ring
      rw [hm,hw]
      unfold shrink C
      calc
        _ = ((1-25/(12*d.b))/(1-79/(105*d.b))*(1-79/(105*d.b)))*(meanChords v/6) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hden]; ring
    rw [he]
    nlinarith only [h,htr]
  let f:=fun x=>d.W x*K A k+slope A k*(d.W x*(v-k)-d.W x*truncated v x)
  have hfi : IntegrableOn f (Ioc (0:ℝ) 1) :=
    (int_unit ((continuous_W d).mul continuous_const)).add ((hvw.sub hu).const_mul _)
  have hpoint (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) : d.W x*K A (v+log x)≤ f x := by
    rw [K_max]
    have hmax : max 0 (v+log x)=v-truncated v x := by
      unfold truncated
      rcases le_total v (-log x) with h|h
      · rw [max_eq_left (by linarith),min_eq_left h,sub_self]
      · rw [max_eq_right (by linarith),min_eq_right h]; ring
    rw [hmax]
    have h0 : 0≤ v-truncated v x := sub_nonneg.mpr (min_le_left _ _)
    have h :=mul_le_mul_of_nonneg_left (tangent hA hk.1 (hk.2.trans hvA) h0) (d.W_bounds x).1
    unfold f
    nlinarith only [h]
  have hI : I d A v≤∫ x in Ioc (0:ℝ) 1,f x := by
    apply integral_mono_of_nonneg ?_ hfi ?_
    · filter_upwards with x
      exact mul_nonneg (d.W_bounds x).1 (K_pos hA _)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      exact hpoint x hx
  unfold f at hI
  have hi1 : IntegrableOn (fun x=>d.W x*K A k) (Ioc (0:ℝ) 1) := int_unit ((continuous_W d).mul continuous_const)
  have hi2 : IntegrableOn (fun x=>slope A k*(d.W x*(v-k)-d.W x*truncated v x)) (Ioc (0:ℝ) 1) := (hvw.sub hu).const_mul _
  rw [integral_add hi1 hi2,integral_mul_const,integral_const_mul,integral_sub hvw hu,integral_mul_const,windowMass_eq] at hI
  linarith only [hI,mul_nonpos_of_nonneg_of_nonpos hs (by linarith only [hmean] : windowMass d.b*(v-k)-(∫ x in Ioc (0:ℝ) 1,d.W x*truncated v x)≤0)]

end
end Second.Frames


