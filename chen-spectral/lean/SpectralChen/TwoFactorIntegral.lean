import SpectralChen.EndpointPair

/-!
# Integration using the smaller of two factor lengths

Sorting the labelled length pair eliminates the factorial in the mass.
The half-open intervals in this formula agree up to their null endpoints.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SpectralChen.Shape
open Cubature

def pairDensity (F : List ℝ → ℝ) (x : ℝ) :=
  weighted (fun l => ENNReal.ofReal (F l)) [x,1-x]

theorem pairDensity_eq (F : List ℝ → ℝ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    pairDensity F x = ENNReal.ofReal (F [x,1-x] / (x*(1-x))) := by
  have hy : 0 < 1-x := by linarith
  rw [pairDensity,weighted,Endpoint.weighted_eq (show ∀ t ∈ [x,1-x], 0 < t by simp [hx,hy]),
    List.prod_cons,List.prod_cons,List.prod_nil,mul_one]

theorem pair_mass {F : List ℝ → ℝ} (hr : regularReal F) (hs : symmetricReal F)
    (hn : ∀ l, 0 ≤ F l) (hi : Integrable (liftShape 1 F) law) :
    ENNReal.ofReal (simplexMass 1 F) = ∫⁻ x in Ioc (0:ℝ) (1/2), pairDensity F x := by
  let pair := pairDensity F
  have measurable_pair : Measurable pair :=
    regular_weighted (H := fun l => ENNReal.ofReal (F l))
      (fun {_} _ {_} hl => (hr hl).ennreal_ofReal)
      (.cons measurable_id (.cons (measurable_const.sub measurable_id) .nil))
  have pair_reflect (x : ℝ) : pair (1-x) = pair x := by
    simp only [pair,pairDensity,sub_sub_cancel]
    exact symmetric_weighted (H := fun l => ENNReal.ofReal (F l))
      (fun {_ _} h => congrArg ENNReal.ofReal (hs h)) (List.Perm.swap _ _ _)
  have half_eq :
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
  rw [simplexMass,ENNReal.ofReal_toReal (finite_layer 1 hr hs hn hi).ne, unordered, simplex]
  change (∫⁻ x in Ioc (0:ℝ) 1, pair x) / ((1+1 : ℕ).factorial : ℝ≥0∞) = _
  have hd : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1),
    lintegral_union measurableSet_Ioc hd, ← half_eq, ← two_mul]
  norm_num [Nat.factorial]
  rw [div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel
    (by norm_num) (by norm_num),mul_one]

end SpectralChen.Shape
