import SpectralChen.AbsoluteRegular
import SpectralChen.AbsolutePairValues
import SpectralChen.TwoFactorIntegral

/-!
# The two-factor integral of the clipped column gain

The endpoints 11/140 and 83/500 enclose the support of the residual
on the half interval. On this small region a single affine reading
suffices. Everywhere else the residual is zero.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SpectralChen.Absolute.PairBound
open Shape Wave Endpoint Endpoint.Pair Cubature

private theorem low {x : ℝ} (hx : 0 < x) (ht : x ≤ 3/20) :
    X [x,1-x] c = x ∧ numeratorAt e₀ [x,1-x] = 1.21*x - 1.4*x^2 := by
  constructor
  · have h : x ≤ c := ht
    simp only [X,diff,ramp_pos c_pos.le,ramp_neg (show c-(1-x) ≤ 0 by unfold c; linarith),
      ramp_pos (sub_nonneg.mpr h),ramp_neg (show c-x-(1-x) ≤ 0 by unfold c; linarith)]
    ring
  rw [numerator hx (by linarith),ramp_pos (sub_nonneg.mpr ht),
    ramp_pos (show 0 ≤ 7/20-x by linarith)]
  ring

private theorem short {x : ℝ} (hx : 3/20 ≤ x) (ht : x ≤ 1/2) :
    X [x,1-x] c = 3/20 := by
  have h : c ≤ x := hx
  simp only [X,diff,ramp_pos c_pos.le,ramp_neg (show c-(1-x) ≤ 0 by unfold c; linarith),
    ramp_neg (sub_nonpos.mpr h),ramp_neg (show c-x-(1-x) ≤ 0 by unfold c; linarith)]
  simp [c]

private theorem middle {x : ℝ} (hx : 3/20 ≤ x) (ht : x ≤ 7/20) :
    numeratorAt e₀ [x,1-x] = -0.03 + 1.41*x - 1.4*x^2 := by
  rw [numerator (by linarith : 0 < x) (by linarith),ramp_neg (sub_nonpos.mpr hx),
    ramp_pos (sub_nonneg.mpr ht)]
  ring

private theorem last {x : ℝ} (hx : 7/20 ≤ x) (ht : x ≤ 1/2) :
    numeratorAt e₀ [x,1-x] = 0.292 := by
  rw [numerator (by linarith : 0 < x) ht,ramp_neg (sub_nonpos.mpr hx),
    ramp_neg (show 3/20-x ≤ 0 by linarith)]
  norm_num

private lemma vanishes {u v : ℝ} (hu : 0 ≤ u) (hd : 11*u ≤ 10*v) :
    R (u/Real.sqrt c) (v/Real.sqrt c) ≤ 0/c := by
  have hs := Real.sqrt_pos_of_pos c_pos
  have h₁ : u/Real.sqrt c - 10*(v/Real.sqrt c - u/Real.sqrt c) ≤ 0 := by
    field_simp
    linarith
  have h₂ : -(u/Real.sqrt c) - 4*(v/Real.sqrt c - u/Real.sqrt c) ≤ 0 := by
    field_simp
    linarith
  rw [R,max_eq_right (min_le_of_left_le h₁),max_eq_right (min_le_of_right_le h₂)]
  simp

private lemma affine (u v : ℝ) :
    R (u/Real.sqrt c) (v/Real.sqrt c) ≤ (u-10*(v-u))^2/c := by
  refine (R_le (τ := -10) (by norm_num) (by norm_num)).trans_eq ?_
  rw [show u/Real.sqrt c + -10*(v/Real.sqrt c-u/Real.sqrt c) =
      (u-10*(v-u))/Real.sqrt c by ring,div_pow,Real.sq_sqrt c_pos.le]

private theorem at_point {x u v w : ℝ} (hx : 0 < x) (hm : x ≤ 1/2)
    (hu : X [x,1-x] c = u) (hv : numeratorAt e₀ [x,1-x] = v)
    (hr : R (u/Real.sqrt c) (v/Real.sqrt c) ≤ w/c) :
    ENNReal.ofReal (((0.3*u+0.7*v)^2-w)/(x*(1-x))/c) ≤ pairDensity J₀ x := by
  have hy : 0 < 1-x := by linarith
  rw [pairDensity_eq _ hx hm,J₀,U,V₀,columnAt,hu,hv,div_right_comm,sub_div]
  have hq : Q (u/Real.sqrt c) (v/Real.sqrt c) = (0.3*u+0.7*v)^2/c := by
    rw [Q,← mul_div_assoc,← mul_div_assoc,← add_div,div_pow,Real.sq_sqrt c_pos.le]
  rw [hq]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (sub_le_sub_left hr _) (by positivity))

private theorem on_piece (A B C D E : ℝ) {u v : ℝ} (hu : 0 < u ∨ D = 0)
    (huv : u ≤ v) (hv : v < 1)
    (he : ∀ x ∈ Ioc u v, ENNReal.ofReal (poly A B C D E x / c) ≤ pairDensity J₀ x) :
    ENNReal.ofReal (primitive A B C D E u v / c) ≤ ∫⁻ x in Ioc u v, pairDensity J₀ x := by
  obtain ⟨hi,hf⟩ := integral_poly A B C D E hu huv hv
  rw [← hf,← integral_div]
  exact (minorant (hi.div_const c)).trans
    (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc he))

private theorem bound1 :
    ENNReal.ofReal (piece1/c) ≤ ∫⁻ x in Ioc 0 (11/140), pairDensity J₀ x := by
  apply on_piece _ _ _ _ _ (Or.inr rfl) (by norm_num) (by norm_num)
  rintro x ⟨hu,ht⟩
  have hx : 0 < x := by linarith
  have hm : x ≤ 1/2 := by linarith
  have hy : 0 < 1-x := by linarith
  obtain ⟨hU,hV⟩ := low hx (by linarith)
  have h : 11*x ≤ 10*(1.21*x-1.4*x^2) := by
    linarith only [mul_nonneg hx.le (sub_nonneg.mpr ht)]
  refine le_trans ?_ (at_point hx hm hU hV (vanishes hx.le h))
  apply le_of_eq
  congr 2
  unfold Endpoint.Pair.poly
  field_simp
  ring

private theorem bound2 :
    ENNReal.ofReal (piece2/c) ≤ ∫⁻ x in Ioc (11/140) (3/20), pairDensity J₀ x := by
  apply on_piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  rintro x ⟨hu,ht⟩
  have hx : 0 < x := by linarith
  have hm : x ≤ 1/2 := by linarith
  have hy : 0 < 1-x := by linarith
  obtain ⟨hU,hV⟩ := low hx ht
  refine le_trans ?_ (at_point hx hm hU hV (affine _ _))
  apply le_of_eq
  congr 2
  unfold Endpoint.Pair.poly
  field_simp
  ring

private theorem bound3 :
    ENNReal.ofReal (piece3/c) ≤ ∫⁻ x in Ioc (3/20) 0.166, pairDensity J₀ x := by
  apply on_piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  rintro x ⟨hu,ht⟩
  have hx : 0 < x := by linarith
  have hm : x ≤ 1/2 := by linarith
  have hy : 0 < 1-x := by linarith
  have h₁ := short hu.le hm
  have h₂ := middle hu.le (show x ≤ 7/20 by linarith)
  refine le_trans ?_ (at_point hx hm h₁ h₂ (affine _ _))
  apply le_of_eq
  congr 2
  unfold Endpoint.Pair.poly
  field_simp
  ring

private theorem bound4 :
    ENNReal.ofReal (piece4/c) ≤ ∫⁻ x in Ioc 0.166 (7/20), pairDensity J₀ x := by
  apply on_piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  rintro x ⟨hu,ht⟩
  have hx : 0 < x := by linarith
  have hm : x ≤ 1/2 := by linarith
  have hy : 0 < 1-x := by linarith
  have h₁ := short (by linarith : 3/20 ≤ x) hm
  have h₂ := middle (by linarith : 3/20 ≤ x) ht
  have h : 11*((3:ℝ)/20) ≤ 10*(-0.03+1.41*x-1.4*x^2) := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ht)]
  refine le_trans ?_ (at_point hx hm h₁ h₂ (vanishes (by norm_num) h))
  apply le_of_eq
  congr 2
  unfold Endpoint.Pair.poly
  field_simp
  ring

private theorem bound5 :
    ENNReal.ofReal (piece5/c) ≤ ∫⁻ x in Ioc (7/20) (1/2), pairDensity J₀ x := by
  apply on_piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  rintro x ⟨hu,ht⟩
  have hx : 0 < x := by linarith
  have hm : x ≤ 1/2 := by linarith
  have hy : 0 < 1-x := by linarith
  have h₁ := short (by linarith : 3/20 ≤ x) hm
  have h₂ := last hu.le ht
  refine le_trans ?_ (at_point hx hm h₁ h₂ (vanishes (by norm_num) (by norm_num)))
  apply le_of_eq
  congr 2
  unfold Endpoint.Pair.poly
  field_simp
  ring

theorem pieces :
    piece1/c + piece2/c + piece3/c + piece4/c + piece5/c ≤ simplexMass 1 J₀ := by
  have hn : 0 ≤ simplexMass 1 J₀ := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [pair_mass regular_J₀ symmetric_J₀ J₀_nonneg J₀_integrable,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ (7/20)) (by norm_num : ((7/20):ℝ) ≤ (1/2)),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 0.166) (by norm_num : (0.166:ℝ) ≤ (7/20)),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ (3/20)) (by norm_num : ((3/20):ℝ) ≤ 0.166),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ (11/140)) (by norm_num : ((11/140):ℝ) ≤ (3/20)),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ bound5)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ bound4)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ bound3)
  exact ENNReal.ofReal_add_le.trans (add_le_add bound1 bound2)

end SpectralChen.Absolute.PairBound

namespace SpectralChen.Absolute

theorem pair_lower : 0.626331 ≤ Shape.simplexMass 1 J₀ :=
  PairBound.numerical.trans PairBound.pieces

end SpectralChen.Absolute
