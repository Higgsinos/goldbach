import Chen.Estimates.Common.ReciprocalDouble

/-! The change of variables x=st/X, with the triangular support kept explicit. -/
noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1200000
variable (d : Cell) {a b X t x : ℝ}

def line (a X t x : ℝ) := d.W x / (t*log t*log (max a (X*x/t)))
def triangle (a X t x : ℝ) := if a*t ≤ X*x then line d a X t x else 0

lemma triangle_integrable (ha : 1 < a) (X : ℝ) :
    Integrable (Function.uncurry (triangle d a X))
      ((volume.restrict (Set.Ioc a (X/a))).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
  let s := {p : ℝ × ℝ | a*p.1 ≤ X*p.2}
  have hs : MeasurableSet s := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have he : Function.uncurry (triangle d a X) = s.indicator (Function.uncurry (line d a X)) := by
    ext p
    simp [Function.uncurry,triangle,s,Set.indicator]
  have hc : ContinuousOn (Function.uncurry (line d a X))
      (Set.Icc a (X/a) ×ˢ Set.Icc (0:ℝ) 1) := by
    intro p hp
    have ht := ha.trans_le hp.1.1
    have h₁ : 0 < p.1 := by linarith
    have h₂ := log_pos ht
    have h₃ : 1 < max a (X*p.2/p.1) := ha.trans_le (le_max_left _ _)
    have h₄ : 0 < max a (X*p.2/p.1) := by linarith
    have h₅ := log_pos h₃
    have hw := continuous_W d
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : ℝ × ℝ => d.W q.2 / (q.1*log q.1*log (max a (X*q.2/q.1)))) p
    fun_prop (disch := positivity)
  rw [he,Measure.prod_restrict]
  exact ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator hs

lemma U_short (hX : 0 < X) (ha : 0 < a) (ht : a ≤ t) :
    U d a (X/a) X t = ∫ s in Set.Ioc a (X/t), d.W (s/(X/t))/log s := by
  have hp := ha.trans_le ht
  let f := fun s => d.W (s/(X/t))/log s
  have he : (∫ s in Set.Ioc a (X/a), f s) =
      ∫ s in Set.Ioc a (X/a), (Set.Iic (X/t)).indicator f s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    by_cases h : s ≤ X/t
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp [f,W_large d ((one_lt_div (div_pos hX hp)).mpr (not_le.mp h))]
  rw [setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr
    (div_le_div_of_nonneg_left hX.le ha ht)] at he
  exact he

lemma in_x (hX : 0 < X) (ha : 0 < a) (ht : t ∈ Set.Ioc a (X/a)) :
    (∫ x in Set.Ioc (0:ℝ) 1, triangle d a X t x) =
      ∫ x in Set.Ioc (a*t/X) 1, line d a X t x := by
  have hp := ha.trans ht.1
  have h₀ : 0 < a*t/X := by positivity
  have he : Set.EqOn (triangle d a X t) ((Set.Icc (a*t/X) 1).indicator (line d a X t)) (Set.Ioc 0 1) := by
    intro x hx
    simp [triangle,Set.indicator,div_le_iff₀ hX,mul_comm X x,hx.2]
  have hh : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (a*t/X) 1 = Set.Icc (a*t/X) 1 :=
    Set.inter_eq_right.mpr (fun x hx => ⟨h₀.trans_le hx.1,hx.2⟩)
  rw [setIntegral_congr_fun measurableSet_Ioc he,setIntegral_indicator measurableSet_Icc,hh,
    integral_Icc_eq_integral_Ioc]

lemma slice (hX : 0 < X) (ha' : 1 < a) (ht : t ∈ Set.Ioc a (X/a)) :
    U d a (X/a) X t / log t = X * ∫ x in Set.Ioc (0:ℝ) 1, triangle d a X t x := by
  have ha : 0 < a := by linarith
  have hp := ha.trans ht.1
  have hc := div_pos hp hX
  have h₁ : a ≤ X/t := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp ht.2)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hc.le
  have h₃ : X/t * (t/X) = 1 := by field_simp
  have hi := intervalIntegral.integral_comp_mul_right (a := a) (b := X/t)
    (line d a X t) hc.ne'
  rw [intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₂,h₃,
    ←mul_div_assoc,smul_eq_mul] at hi
  rw [U_short d hX ha ht.1.le,in_x d hX ha ht,←integral_div]
  have he : X * (∫ x in Set.Ioc (a*t/X) 1, line d a X t x) =
      t * ∫ s in Set.Ioc a (X/t), line d a X t (s*(t/X)) := by
    rw [hi]
    field_simp
  rw [he,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have he₁ : X*(s*(t/X))/t = s := by field_simp
  have he₂ : s/(X/t) = s*(t/X) := by field_simp
  have hlt := log_pos (ha'.trans ht.1)
  have hls := log_pos (ha'.trans hs.1)
  simp only [line,he₁,max_eq_right hs.1.le,he₂]
  field_simp

end SignedReflection.Reciprocal.Window
