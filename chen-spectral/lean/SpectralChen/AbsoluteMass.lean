import SpectralChen.AbsoluteShift
import SpectralChen.AbsolutePair
import SpectralChen.AbsoluteMeshTriple

/-!
# Mass available for the comparison after the support displacement

Only the third layer is used on the row side. On the column side
the first, second and third layers contribute with the same sign.
-/

noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Absolute
open Shape Wave Endpoint

lemma lift_nonnegative {F : List ℝ → ℝ} (h : ∀ l, 0 ≤ F l) (w : Shape.Sample) :
    0 ≤ liftShape 1 F w :=
  mul_nonneg (inv_nonneg.mpr (residual_nonneg zero_lt_one w)) (h _)

lemma lift_square (F : List ℝ → ℝ) (w : Shape.Sample) :
    wave F w ^ 2 = (residual w.1 w.2 1)⁻¹ * F (Shape.lengths w.1 w.2 1)^2 := by
  rw [wave,div_pow,Real.sq_sqrt (residual_nonneg zero_lt_one w),div_eq_inv_mul]

lemma lift_distance (F G : List ℝ → ℝ) (w : Shape.Sample) :
    (wave F w - wave G w)^2 =
      (residual w.1 w.2 1)⁻¹ * (F (Shape.lengths w.1 w.2 1)-G (Shape.lengths w.1 w.2 1))^2 := by
  rw [wave,wave,← sub_div,div_pow,Real.sq_sqrt (residual_nonneg zero_lt_one w),div_eq_inv_mul]

theorem pay_lower : 0.03611870 < ∫ w, liftShape 1 pay w ∂law := by
  have ha := (memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A
  have hd : Integrable (fun w => (wave B w - wave B₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_B.sub mem_B₀).aestronglyMeasurable).mp (mem_B.sub mem_B₀)
  have hb := pay_integrable.add ((ha.const_mul 0.00000002).add (hd.const_mul 12500000))
  have ht := setIntegral_mono_on (s := level 2) Phi₀_integrable.integrableOn
    hb.integrableOn (measurable_level _) (by
      intro w hw
      have he : 3 ≤ (Shape.lengths w.1 w.2 1).length := by
        rw [lengths_count,show w.1=2 from hw]
      simp only [Pi.add_apply,liftShape,Phi₀,pay_at he,lift_square,lift_distance]
      have h := mul_le_mul_of_nonneg_left (phi_shift (A (Shape.lengths w.1 w.2 1))
        (B₀ (Shape.lengths w.1 w.2 1)) (B (Shape.lengths w.1 w.2 1)) (D (Shape.lengths w.1 w.2 1)))
        (inv_nonneg.mpr (residual_nonneg zero_lt_one w))
      linarith only [h])
  have hp := ht.trans (setIntegral_le_integral hb (Eventually.of_forall fun w => by
    simp only [Pi.add_apply]
    exact add_nonneg (lift_nonnegative (fun l => (pay_bounds l).1) w) (by positivity)))
  rw [level_integral 2 regular_Phi₀ symmetric_Phi₀ Phi₀_nonneg Phi₀_integrable.integrableOn,
    integral_add' pay_integrable ((ha.const_mul _).add (hd.const_mul _)),
    integral_add' (ha.const_mul _) (hd.const_mul _),integral_const_mul,
    integral_const_mul,norm_A,row_difference] at hp
  have hz := triple_row_sharp.trans hp
  norm_num [gap,a] at hz ⊢
  linarith only [hz]

theorem singleton_gain :
    0.414669 ≤ ∫ w in level 0, liftShape 1 J₀ w ∂law := by
  rw [level,singleton_mass,integral_dirac]
  have hx : X [1] c = 3/20 := by norm_num [X,diff,ramp,c]
  have hy : numeratorAt e₀ [1] = 73/250 := by
    norm_num [numeratorAt,X,Y,diff,ramp,e₀,alpha,beta,j,c]
  change 0.414669 ≤ (1:ℝ)⁻¹ * J₀ [1]
  rw [inv_one,one_mul,J₀,U,V₀,columnAt,hx,hy]
  have h := R_le (u := 3/20/Real.sqrt c) (v := 73/250/Real.sqrt c)
    (τ := -75/71) (by norm_num) (by norm_num)
  rw [show 3/20/Real.sqrt c + (-75/71)*(73/250/Real.sqrt c-3/20/Real.sqrt c) = 0 by ring,
    zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  apply le_sub_iff_add_le.mpr
  unfold Q
  rw [show 0.3*(3/20/Real.sqrt c)+0.7*(73/250/Real.sqrt c) = (1247/5000)/Real.sqrt c by ring,
    div_pow,Real.sq_sqrt c_pos.le]
  exact (add_le_of_nonpos_right h).trans (by norm_num [c])

theorem endpoint_gain : 1.25525886 ≤ ∫ w, liftShape 1 J₀ w ∂law := by
  have hp : 0 ≤ ∫ w in {w : Shape.Sample | 3 ≤ w.1}, liftShape 1 J₀ w ∂law :=
    integral_nonneg (lift_nonnegative J₀_nonneg)
  rw [tail_from_four J₀_integrable,
    level_integral 1 regular_J₀ symmetric_J₀ J₀_nonneg J₀_integrable.integrableOn,
    level_integral 2 regular_J₀ symmetric_J₀ J₀_nonneg J₀_integrable.integrableOn] at hp
  linarith only [hp,singleton_gain,pair_lower,triple_col_sharp]

theorem J_lower : 1.255255 < ∫ w, liftShape 1 J w ∂law := by
  have hu := (memLp_two_iff_integrable_sq mem_U.aestronglyMeasurable).mp mem_U
  have hv := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  have hd : Integrable (fun w => (wave V w - wave V₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_V.sub mem_V₀).aestronglyMeasurable).mp (mem_V.sub mem_V₀)
  have hb := (hu.add hv).const_mul 0.000001
  have ht := integral_mono J₀_integrable (J_integrable.add (hb.add (hd.const_mul 500000000))) (by
    intro w
    simp only [Pi.add_apply,liftShape,J,J₀,lift_square,lift_distance]
    have h := mul_le_mul_of_nonneg_left (J_shift (U (Shape.lengths w.1 w.2 1))
      (V (Shape.lengths w.1 w.2 1)) (V₀ (Shape.lengths w.1 w.2 1)))
      (inv_nonneg.mpr (residual_nonneg zero_lt_one w))
    linarith only [h])
  rw [integral_add' J_integrable (hb.add (hd.const_mul _)),integral_add' hb (hd.const_mul _),
    integral_const_mul,integral_const_mul,integral_add' hu hv,norm_U,norm_V₀] at ht
  have hz := column_difference
  have he := endpoint_gain.trans ht
  norm_num [normAt,c,e₀,alpha,beta,j,gap] at he hz ⊢
  linarith only [he,hz]

end SpectralChen.Absolute
