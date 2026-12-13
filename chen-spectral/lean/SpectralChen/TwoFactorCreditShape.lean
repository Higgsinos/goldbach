import SpectralChen.AbsoluteStable
import SpectralChen.TwoFactorIntegral

/-!
# The two-factor row charge
Switching the admissible rows from one or two prime factors to just one
would add the same calibrated charge to rows with exactly two factors.
Even this single layer exceeds twice the initial income of the method.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SpectralChen.TwoFactor
open Shape Wave ShapeBox


def exactlyTwo (F : Form) (l : List ℝ) := if l.length = 2 then F l else 0
def cost := exactlyTwo (fun l => charge ratio (A l) (B l))
def gainTwo := exactlyTwo (fun l => firstMass ratio (A l) (B l))

private theorem stable_two {F : Form} (h : Stable F) : Stable (exactlyTwo F) := by
  convert (h.cut 2).sub (h.cut 3) using 1
  funext l
  unfold exactlyTwo
  split_ifs <;> first | omega | ring

theorem stable_gain : Stable gainTwo := stable_two (stable_A.gain stable_B)

theorem stable_cost : Stable cost := by
  apply stable_two
  convert (stable_A.mul stable_B).part.add ((stable_A.gain stable_B).scale (1-ratio)) using 1
  funext l
  rw [charge_eq, secondMass_eq ratio_ge]
  change firstMass _ _ _ + _ = _ + _ * firstMass ratio (A l) (B l)
  ring

theorem regular_cost : regularReal cost := by
  intro α _ L hl
  have ha : Measurable (fun x => A (L x)) := (regular_wave hl measurable_const).div_const _
  have hb : Measurable (fun x => B (L x)) := (regular_wave hl measurable_const).div_const _
  exact Measurable.ite (measurableSet_eq_fun (Absolute.coord_length hl) measurable_const)
    (measurable_charge_fn ratio_ge ha hb) measurable_const

theorem charge_pos {s : ℝ} (hs : 1 ≤ s) (x y : ℝ) : 0 ≤ charge s x y := by
  rw [charge_eq]
  exact add_nonneg (masses_bound hs _ _).1 (masses_bound hs _ _).2.1

theorem cost_pos (l : List ℝ) : 0 ≤ cost l := by
  unfold cost exactlyTwo
  split
  · exact charge_pos ratio_ge _ _
  exact le_rfl

theorem cost_integrable : Integrable (liftShape 1 cost) law := by
  apply Absolute.dominated_lift regular_cost mem_A mem_B
  intro l
  refine ⟨cost_pos _,?_⟩
  unfold cost exactlyTwo
  split
  · have h := (masses_bound ratio_ge (A l) (B l)).2.2
    rw [abs_mul] at h
    have hm := sq_nonneg (|A l| - |B l|)
    rw [sub_sq,sq_abs,sq_abs] at hm
    linarith [sq_nonneg (A l),sq_nonneg (B l)]
  positivity

private theorem symmetric_cost : symmetricReal cost := fun h => stable_cost.perm h

theorem charged {s : ℝ} (hs : 1 ≤ s) (x y : ℝ) :
    x*y ≤ s * charge s x y := by
  rw [charge_eq]
  have h := (masses_bound hs x y).2.1
  linarith only [secondMass_eq hs x y,le_max_left (x*y) 0,
    mul_nonneg (sub_nonneg.mpr hs) h]

private theorem pair_wave {x t : ℝ} (hx : 0 < x) (hu : x ≤ 1/2)
    (ht : 0 < t) (hv : t ≤ 1/2) :
    X [x,1-x] t = min x t := by
  simp only [X,diff,ramp_pos ht.le,ramp_neg (show t-(1-x) ≤ 0 by linarith),
    ramp_neg (show t-x-(1-x) ≤ 0 by linarith),sub_zero]
  rcases le_total x t with h|h
  · rw [ramp_pos (sub_nonneg.mpr h),min_eq_left h]; ring
  rw [ramp_neg (sub_nonpos.mpr h),min_eq_right h,sub_zero]

private theorem density {x f : ℝ} (hx : 0 < x) (hu : x ≤ 1/2)
    (hf : f * (x*(1-x)) ≤ min x a * min x b / a) :
    ENNReal.ofReal (f / ratio) ≤ pairDensity cost x := by
  have he := charged ratio_ge (A [x,1-x]) (B [x,1-x])
  rw [AB,pair_wave hx hu a_pos (by norm_num [a]),pair_wave hx hu b_pos (by linarith [b_le])] at he
  rw [pairDensity_eq cost hx hu]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by linarith [ratio_ge]) (mul_pos hx (by linarith)),mul_comm (cost _)]
  exact hf.trans he

private theorem affine {p q u v : ℝ} (hp : p ≤ q)
    (hn : ∀ x ∈ Ioc p q, 0 ≤ u*x+v)
    (h : ∀ x ∈ Ioc p q, ENNReal.ofReal ((u*x+v)/ratio) ≤ pairDensity cost x) :
    ENNReal.ofReal ((u*((q^2-p^2)/2) + (q-p)*v)/ratio) ≤
    ∫⁻ x in Ioc p q, pairDensity cost x := by
  have hi : IntervalIntegrable (fun x => u*x) volume p q :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ => v) volume p q := continuous_const.intervalIntegrable _ _
  have hh : 0 ≤ ratio := zero_le_one.trans ratio_ge
  rw [← integral_id,← intervalIntegral.integral_const_mul,← smul_eq_mul,
    ← intervalIntegral.integral_const,← intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_of_le hp,← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((hi.add hj).1.div_const ratio)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => div_nonneg (hn x hx) hh))]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc h)

theorem pair_lower : 0.31 ≤ simplexMass 1 cost := by
  have ha : a ≤ b := by norm_num [a,b,gap]
  have hb : b ≤ 1/2 := by linarith [b_le]
  have h₁ := affine (p:=0) (q:=a) (u:=10) (v:=0) a_pos.le
    (by rintro x ⟨hx,_⟩; positivity) (by
      rintro x ⟨hx,hu⟩
      apply density hx (hu.trans (ha.trans hb))
      rw [min_eq_left hu,min_eq_left (hu.trans ha)]
      unfold a
      linarith only [pow_pos hx 3])
  have h₂ := affine (p:=a) (q:=b) (u:=16/9) (v:=8/9) ha
    (by rintro x ⟨hx,_⟩; have := a_pos.trans hx; positivity) (by
      rintro x ⟨hx,hu⟩
      apply density (a_pos.trans hx) (hu.trans hb)
      rw [min_eq_right hx.le,min_eq_left hu,mul_div_cancel_left₀ _ a_pos.ne']
      linarith only [mul_nonneg (a_pos.trans hx).le (sq_nonneg (1-4*x))])
  have h₃ := affine (p:=b) (q:=1/2) (u:=0) (v:=4*b) hb
    (by intro _ _; rw [zero_mul,zero_add]; have := b_pos; positivity) (by
      rintro x ⟨hx,hu⟩
      apply density (b_pos.trans hx) hu
      rw [min_eq_right (ha.trans hx.le),min_eq_right hx.le,mul_div_cancel_left₀ _ a_pos.ne']
      linarith only [mul_nonneg b_pos.le (sq_nonneg (1-2*x))])
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ simplexMass 1 cost from ENNReal.toReal_nonneg)).mp
  rw [pair_mass regular_cost symmetric_cost cost_pos cost_integrable,
    ← Ioc_union_Ioc_eq_Ioc b_pos.le hb,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc a_pos.le ha,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  unfold b a ratio d₀ e gap j beta c
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem cost_mass : 0.31 ≤ ∫ w, liftShape 1 cost w ∂law := by
  have hn : ∀ w, 0 ≤ liftShape 1 cost w := fun w =>
    mul_nonneg (inv_nonneg.mpr (residual_nonneg zero_lt_one w)) (cost_pos _)
  refine pair_lower.trans ?_
  rw [← level_integral 1 regular_cost symmetric_cost cost_pos cost_integrable.integrableOn]
  exact setIntegral_le_integral cost_integrable (Eventually.of_forall hn)

end SpectralChen.TwoFactor

