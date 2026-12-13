import SpectralChen.CubatureLowMesh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A direct analytic evaluation of the two-factor column

On the half interval the numerator has three polynomial pieces. Their
squares divided by x(1-x) have only quadratic and simple-pole terms.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace SpectralChen.Endpoint.Pair
open Shape Wave Cubature

def pair (x : ℝ) := columnDensity [x,1-x]

theorem measurable_pair : Measurable pair :=
  regular_column (.cons measurable_id (.cons (measurable_const.sub measurable_id) .nil))

theorem pair_reflect (x : ℝ) : pair (1-x) = pair x := by
  rw [pair,pair,sub_sub_cancel]
  have h : ([1-x,x] : List ℝ).Perm [x,1-x] := List.Perm.swap _ _ _
  apply symmetric_weighted (H := fun l => ENNReal.ofReal (V₀ l ^ 2)) _ h
  intro l k hp
  simp only [V₀,columnAt,numeratorAt,X,Y,diff_perm _ hp]

theorem half_eq :
    (∫⁻ x in Ioc (0:ℝ) (1/2), pair x) = ∫⁻ x in Ioc (1/2:ℝ) 1, pair x := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hm := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := (1/2:ℝ)) (b := 1))
  have he : (fun t : ℝ => 1-t) ⁻¹' Ioc (1/2) 1 = Ico 0 (1/2) := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [hp.map_eq,he,restrict_Ico_eq_restrict_Ioc] at hm
  rw [hm,lintegral_map measurable_pair hp.measurable]
  exact lintegral_congr fun x => (pair_reflect x).symm

theorem mass_eq :
    ENNReal.ofReal (massV 1) = ∫⁻ x in Ioc (0:ℝ) (1/2), pair x := by
  rw [massV,simplexMass,ENNReal.ofReal_toReal (massV_finite 1).ne, unordered, simplex]
  change (∫⁻ x in Ioc (0:ℝ) 1, pair x) / ((1+1 : ℕ).factorial : ℝ≥0∞) = _
  have hd : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1),
    lintegral_union measurableSet_Ioc hd, ← half_eq, ← two_mul]
  norm_num [Nat.factorial]
  rw [div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel
    (by norm_num) (by norm_num),mul_one]

def poly (A B C D E x : ℝ) := A*x^2 + B*x + C + D*x⁻¹ + E*(1-x)⁻¹

def primitive (A B C D E u v : ℝ) :=
  A * ((v^3-u^3)/3) + B*((v^2-u^2)/2) + (v-u)*C +
    D * log (v/u) + E * log ((1-u)/(1-v))

theorem integral_poly (A B C D E : ℝ) {u v : ℝ} (hu : 0 < u ∨ D = 0)
    (huv : u ≤ v) (hv : v < 1) :
    IntegrableOn (poly A B C D E) (Ioc u v) ∧
    (∫ x in Ioc u v, poly A B C D E x) = primitive A B C D E u v := by
  have hA : IntervalIntegrable (fun x => A*x^2) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x => B*x) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun _ => C) volume u v := intervalIntegrable_const
  have hD : IntervalIntegrable (fun x => D*x⁻¹) volume u v ∧
      (∫ x in u..v, D*x⁻¹) = D * log (v/u) := by
    rcases hu with hu|rfl
    · refine ⟨?_,by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hu
        (hu.trans_le huv)]⟩
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hu.trans_le hx.1).ne')
    · simp
  have hE : IntervalIntegrable (fun x => E*(1-x)⁻¹) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx => (sub_pos.mpr (hx.2.trans_lt hv)).ne')
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    ((((hA.add hB).add hC).add hD.1).add hE),?_⟩
  rw [← intervalIntegral.integral_of_le huv]
  unfold poly
  rw [intervalIntegral.integral_add (((hA.add hB).add hC).add hD.1) hE,
    intervalIntegral.integral_add ((hA.add hB).add hC) hD.1,
    intervalIntegral.integral_add (hA.add hB) hC,intervalIntegral.integral_add hA hB,
    hD.2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹),
    integral_inv_of_pos (sub_pos.mpr hv) (sub_pos.mpr (huv.trans_lt hv)),integral_id,integral_pow]
  norm_num [primitive]

theorem pair_expansion {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    pair x = ENNReal.ofReal ((numeratorAt e₀ [x,1-x])^2 / (x*(1-x)) / c) := by
  have hy : 0 < 1 - x := by linarith
  rw [pair,column_eq (show ∀ t ∈ [x,1-x], 0 < t by simp [hx,hy]),
    V₀,columnAt,div_pow,Real.sq_sqrt c_pos.le,List.prod_cons,List.prod_cons,List.prod_nil,mul_one,
    div_right_comm]

theorem numerator {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    numeratorAt e₀ [x,1-x] =
      43/100 * (7/20 - ramp (7/20-x)) +
      7/5 * ((7/20)^2 - ramp (7/20-x)^2) - 1/5 * (3/20 - ramp (3/20-x)) := by
  have he : ([x,1-x] : List ℝ).Perm [1-x,x] := List.Perm.swap _ _ _
  have ht : ∀ u ∈ [x], 0 ≤ u := by simp [hx.le]
  have h₁ : e₀ ≤ 1-x := by unfold e₀; linarith
  have h₂ : c ≤ 1-x := by unfold c; linarith
  have hX (t : ℝ) (h : t ≤ 1-x) : X [x,1-x] t = X [x] t :=
    (diff_perm _ he _).trans (X_inert ht h)
  have hY : Y [x,1-x] e₀ = Y [x] e₀ :=
    (diff_perm _ he _).trans (Y_inert ht h₁)
  rw [numeratorAt,hX _ h₁,hX _ h₂,hY]
  simp only [X,Y,diff,ramp_pos e₀_pos.le,ramp_pos c_pos.le]
  unfold alpha beta j c e₀
  ring

theorem piece (A B C D E : ℝ) {u v : ℝ} (hu : 0 < u ∨ D = 0)
    (huv : u ≤ v) (hv : v < 1)
    (he : ∀ x ∈ Ioc u v, pair x = ENNReal.ofReal (poly A B C D E x / c)) :
    ENNReal.ofReal (primitive A B C D E u v / c) ≤ ∫⁻ x in Ioc u v, pair x := by
  obtain ⟨hi,hf⟩ := integral_poly A B C D E hu huv hv
  rw [← hf, ← integral_div]
  have hg : ∀ᵐ x ∂volume.restrict (Ioc u v), pair x = ENNReal.ofReal (poly A B C D E x / c) :=
    (ae_restrict_mem measurableSet_Ioc).mono he
  rw [lintegral_congr_ae hg]
  exact minorant (hi.div_const c)

def firstPiece := primitive (-1.96) 1.428 (-0.0361) 0 0.0361 0 (3/20)
def secondPiece := primitive (-1.96) 1.988 (-0.0841) 0.0009 0.0004 (3/20) (7/20)
def thirdPiece := primitive 0 0 0 0.085264 0.085264 (7/20) (1/2)

theorem first_integral :
    ENNReal.ofReal (firstPiece / c) ≤ ∫⁻ x in Ioc (0:ℝ) (3/20), pair x := by
  apply piece _ _ _ _ _ (Or.inr rfl) (by norm_num) (by norm_num)
  intro x hx
  have hx' := hx.1
  have h₁ := hx.2
  have h₂ : x ≤ 1/2 := by linarith
  rw [pair_expansion hx' h₂,numerator hx' h₂,
    ramp_pos (show 0 ≤ 7/20 - x by linarith),ramp_pos (sub_nonneg.mpr h₁)]
  have hp : 0 < 1 - x := by linarith
  unfold poly
  congr 2
  field_simp
  ring

theorem second_integral :
    ENNReal.ofReal (secondPiece / c) ≤ ∫⁻ x in Ioc (3/20:ℝ) (7/20), pair x := by
  apply piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  intro x hx
  have h₁ := hx.2
  have hx' : 0 < x := by linarith [hx.1]
  have h₂ : x ≤ 1/2 := by linarith
  rw [pair_expansion hx' h₂,numerator hx' h₂,ramp_pos (sub_nonneg.mpr h₁),
    ramp_neg (sub_nonpos.mpr hx.1.le)]
  have hp : 0 < 1 - x := by linarith
  unfold poly
  congr 2
  field_simp
  ring

theorem third_integral :
    ENNReal.ofReal (thirdPiece / c) ≤ ∫⁻ x in Ioc (7/20:ℝ) (1/2), pair x := by
  apply piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  rw [pair_expansion hx' hx.2,numerator hx' hx.2,ramp_neg (sub_nonpos.mpr hx.1.le),
    ramp_neg (show 3/20 - x ≤ 0 by linarith [hx.1])]
  have hp : 0 < 1 - x := by linarith [hx.2]
  unfold poly
  congr 2
  field_simp
  ring

theorem pieces_sum : firstPiece / c + secondPiece / c + thirdPiece / c ≤ massV 1 := by
  have hn : 0 ≤ massV 1 := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [mass_eq, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 7/20)
    (by norm_num : (7/20:ℝ) ≤ 1/2), lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl), ← Ioc_union_Ioc_eq_Ioc
    (by norm_num : (0:ℝ) ≤ 3/20) (by norm_num : (3/20:ℝ) ≤ 7/20),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add first_integral second_integral))
      third_integral)

private theorem log_five {x a b : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (he : (1+x)/(1-x) = a)
    (hb : b ≤ 2*(x + x^3/3 + x^5/5 + x^7/7 + x^9/9)) :
    b ≤ log a := by
  have h := Real.sum_range_le_log_div hx hu 5
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [hb,h]

private theorem log0 : 0.162518929 ≤ log (20/17) :=
  log_five (x := 3/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log1 : 0.847289035 ≤ log (7/3) :=
  log_five (x := 2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log2 : 0.268263986 ≤ log (17/13) :=
  log_five (x := 2/15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log3 : 0.356674942 ≤ log (10/7) :=
  log_five (x := 3/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log4 : 0.262364264 ≤ log (13/10) :=
  log_five (x := 3/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem numerical : 0.83157927 ≤ firstPiece / c + secondPiece / c + thirdPiece / c := by
  norm_num [firstPiece,secondPiece,thirdPiece,primitive,c]
  linarith only [log0,log1,log2,log3,log4]

end SpectralChen.Endpoint.Pair

namespace SpectralChen.Endpoint

/-- A direct estimate slightly stronger than the rounded lower table entry. -/
theorem massV_two : 0.83157927 ≤ massV 1 := Pair.numerical.trans Pair.pieces_sum

theorem table_of_three (h₁ : third ≤ 0.08448049) (h₂ : high ≤ 0.04311362)
    (h₃ : 0.252419037 ≤ massV 2) : Table :=
  ⟨h₁,h₂,le_trans (by norm_num) massV_two,h₃⟩

end SpectralChen.Endpoint
