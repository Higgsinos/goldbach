import SpectralChen.AbsoluteCap
import SpectralChen.ShapeBoxProfiles

/-! # Compact row and column tests for the absolute moment -/

noncomputable section
namespace SpectralChen.ShapeBox
variable {F G : Form}

theorem Stable.sub (hf : Stable F) (hg : Stable G) :
    Stable (fun l => F l - G l) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Stable.min (hf : Stable F) (hg : Stable G) :
    Stable (fun l => min (F l) (G l)) := by
  have he (x y : ℝ) : x - max (x-y) 0 = Min.min x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]
  simpa only [he] using hf.sub (hf.sub hg).part

end SpectralChen.ShapeBox

namespace SpectralChen.Absolute
open ShapeBox Wave

def credit (l : List ℝ) := min (linear l) (D l ^ 2 / 2)
def pay (l : List ℝ) := cap (linear l) (D l ^ 2)

theorem linear_bounds (l : List ℝ) :
    0 ≤ linear l ∧ linear l ≤ firstMass ratio (A l) (B l) := by
  have h := (masses_bound ratio_ge (A l) (B l)).1
  unfold linear
  split
  · exact ⟨h,le_rfl⟩
  exact ⟨le_rfl,h⟩

theorem credit_bounds (l : List ℝ) :
    0 ≤ credit l ∧ credit l ≤ linear l ∧ credit l ≤ D l^2/2 :=
  ⟨le_min (linear_bounds l).1 (by positivity),min_le_left _ _,min_le_right _ _⟩

theorem pay_bounds (l : List ℝ) : 0 ≤ pay l ∧ pay l ≤ linear l :=
  cap_bounds (linear_bounds l).1 (sq_nonneg _)

theorem pay_at {l : List ℝ} (h : 3 ≤ l.length) :
    pay l = Phi ratio (A l) (B l) (D l) := by
  rw [pay,linear,ite_eq_left h]
  rfl

theorem stable_D : Stable D := by
  rw [show D = fun l => (Real.sqrt (63/20))⁻¹ * (2*X l a+X l c+2*X l (1/5))
    by ext; rw [D,div_eq_inv_mul]]
  exact ((((stable_X (by norm_num [a])).scale 2).add
    (stable_X (by norm_num [c]))).add ((stable_X (by norm_num)).scale _)).scale _

theorem stable_U : Stable U := by
  rw [show U = fun l => (Real.sqrt c)⁻¹ * X l c by ext; rw [U,div_eq_inv_mul]]
  exact (stable_X (by norm_num [c])).scale _

theorem stable_J : Stable J := by
  have hu := stable_U
  have hv := stable_V
  have hd := hv.sub hu
  have hn : Stable (fun l => -U l) := by simpa using hu.scale (-1)
  have hp := (hu.sub (hd.scale 10)).min (hu.add (hd.scale 4))
  have hq := (hn.add (hd.scale 10)).min (hn.sub (hd.scale 4))
  exact ((hu.scale 0.3).add (hv.scale 0.7)).square.sub
    (hp.part.square.add hq.part.square)

theorem stable_credit : Stable credit := by
  rw [show credit = fun l => min (linear l) (2⁻¹*D l ^ 2) by ext; rw [credit,div_eq_inv_mul]]
  exact stable_linear.min (stable_D.square.scale _)

theorem stable_pay : Stable pay := by
  rw [show pay = fun l => extended (linear l) (D l ^ 2) by
    ext l; rw [pay,extended_eq (linear_bounds l).1 (sq_nonneg _)]]
  apply stable_linear.combine stable_D.square extended
  intro c hc
  refine ⟨c,hc,fun x y hx _ => ?_,fun x y z t _ _ _ _ =>
    (cap_change x y z t).trans (le_mul_of_one_le_left (by positivity) hc)⟩
  have hb := cap_bounds (le_max_right x 0) (le_max_right y 0)
  rw [extended,abs_of_nonneg hb.1]
  exact hb.2.trans (max_le ((le_abs_self _).trans hx) (by linarith))

open MeasureTheory Shape

theorem coord_length {α : Type} [MeasurableSpace α] {L : α → List ℝ}
    (hl : Coordinates L) : Measurable (fun x => (L x).length) := by
  induction hl with
  | nil => exact measurable_const
  | cons _ _ ih => exact ih.add_const 1

theorem regular_credit : regularReal credit := by
  intro α _ L hl
  have ha : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
  have hb : Measurable fun x => B (L x) := (regular_wave hl measurable_const).div_const _
  have hm := (firstMass_continuous ratio_ge continuous_fst continuous_snd).measurable.comp
    (ha.prodMk hb)
  simp only [Function.comp_def] at hm
  exact (Measurable.ite (measurableSet_le (measurable_const (a := 3)) (coord_length hl))
    hm measurable_const).min (((regular_D hl).pow_const 2).div_const _)

theorem regular_pay : regularReal pay := by
  intro α _ L hl
  have hc := regular_credit hl
  exact hc.sub ((hc.pow_const 2).div ((regular_D hl).pow_const 2))

theorem pay_integrable : Integrable (liftShape 1 pay) law :=
  dominated_lift regular_pay mem_A mem_B fun l =>
    ⟨(pay_bounds l).1,(pay_bounds l).2.trans ((linear_bounds l).2.trans (mass_upper ratio_ge _ _))⟩

theorem credit_integrable : Integrable (liftShape 1 credit) law :=
  dominated_lift regular_credit mem_A mem_B fun l =>
    ⟨(credit_bounds l).1,(credit_bounds l).2.1.trans
      ((linear_bounds l).2.trans (mass_upper ratio_ge _ _))⟩

theorem J_integrable : Integrable (liftShape 1 J) law :=
  dominated_lift (F := J) (regular_diff regular_V) mem_U mem_V
    fun _ => ⟨QR_nonneg _ _,qr_bound _ _⟩

end SpectralChen.Absolute
