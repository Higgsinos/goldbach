import SpectralChen.IsometryHigh
import Mathlib.Data.List.Sort

/-!
# The fourth factor layer

For the actual thresholds, three lengths below a have total below b. Otherwise
the two largest factors are inert at a. The sign at b reduces to linear regions
of the four-variable ramp after sorting.
-/

noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

private theorem sign_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : 0 ≤ t) (hs : x+y+z ≤ 2*t) :
    X [z,y,x] t ≤ 0 := by
  by_cases h : t ≤ z
  · rw [X_inert (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h,
      (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1]
  simp only [X, diff, ramp_pos ht, ramp_pos (show 0 ≤ t-z by linarith),
    ramp_pos (show 0 ≤ t-y by linarith), ramp_pos (show 0 ≤ t-x by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

private theorem done_three {x y z t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z ≤ t) : X [z,y,x] t = 0 := by
  change X [y,x] t - X [y,x] (t-z) = 0
  rw [(pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t)).1,
    (pair_done (hx.trans hxy) hx (by linarith : y+x ≤ t-z)).1, sub_zero]

private theorem sign_four {x y z w t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) (ht : 1/3 ≤ t) (hu : t ≤ 2/5) :
    X [w,z,y,x] t ≤ 0 := by
  by_cases h : t ≤ w
  · rw [X_inert (show ∀ u ∈ [z,y,x], 0 ≤ u by
      simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]) h]
    exact sign_three hx hxy hyz (by linarith) (by linarith)
  simp only [X, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t-x by linarith), ramp_pos (show 0 ≤ t-y by linarith),
    ramp_pos (show 0 ≤ t-z by linarith), ramp_pos (show 0 ≤ t-w by linarith),
    ramp_neg (show t-w-z ≤ 0 by linarith), ramp_neg (show t-w-y ≤ 0 by linarith),
    ramp_neg (show t-w-z-y ≤ 0 by linarith), ramp_neg (show t-w-z-x ≤ 0 by linarith),
    ramp_neg (show t-w-y-x ≤ 0 by linarith), ramp_neg (show t-z-y-x ≤ 0 by linarith),
    ramp_neg (show t-w-z-y-x ≤ 0 by linarith)]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem four_sorted_at {b x y z w : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 := by
  have hp : ∀ u ∈ [z,y,x], 0 ≤ u := by simp [hx,hx.trans hxy,(hx.trans hxy).trans hyz]
  by_cases h : a ≤ z
  · have ha : 0 ≤ X [w,z,y,x] a := by
      rw [X_inert hp (h.trans hzw), X_inert
        (show ∀ u ∈ [y,x], 0 ≤ u by simp [hx,hx.trans hxy]) h]
      exact (X_two a_pos.le (hx.trans hxy) hx).1
    exact mul_nonpos_of_nonneg_of_nonpos ha (sign_four hx hxy hyz hzw hs hb hbu)
  have he : x+y+z ≤ b := by unfold a at h; linarith
  rw [X_inert hp (show b ≤ w by unfold a at h; linarith [hbu]),
    done_three hx hxy hyz he, mul_zero]

theorem four_sorted {x y z w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) (hs : w+z+y+x = 1) :
    X [w,z,y,x] a * X [w,z,y,x] b ≤ 0 :=
  four_sorted_at (by norm_num [b,gap]) b_le hx hxy hyz hzw hs

theorem four_sign_at {b : ℝ} (hb : 1/3 ≤ b) (hbu : b ≤ 2/5) {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : X l a * X l b ≤ 0 := by
  have he := List.mergeSort_perm l (fun x y => decide (x ≥ y))
  have ho := List.pairwise_mergeSort' (· ≥ ·) l
  obtain ⟨w,z,y,x,hsort⟩ := List.length_eq_four.mp (he.length_eq.trans hl)
  rw [hsort] at he ho
  have hx : 0 ≤ x := hp x (he.mem_iff.mp (by simp))
  have ht := he.sum_eq.trans hs
  simp only [List.sum_cons, List.sum_nil, add_zero] at ht
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil] at ho
  rw [← show X [w,z,y,x] a = X l a from diff_perm _ he a,
    ← show X [w,z,y,x] b = X l b from diff_perm _ he b]
  exact four_sorted_at hb hbu hx ho.2.2 ho.2.1.1 ho.1.1 (by linarith)

theorem four_sign {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : A l * B l ≤ 0 := by
  rw [AB]
  exact div_nonpos_of_nonpos_of_nonneg
    (four_sign_at (by norm_num [b,gap]) b_le hl hp hs) a_pos.le

theorem zero_charge_of_nonpos {u v : ℝ} (h : u*v ≤ 0) : charge ratio u v = 0 := by
  have he : u^2 * max (v/u) 0 = 0 := by
    rw [scaled_positive_part, max_eq_right h]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rw [charge, h₁, zero_mul]
  · simp [charge, h₂, penalty, response]

theorem four_cost {l : List ℝ} (hl : l.length = 4) (hp : ∀ x ∈ l, 0 ≤ x)
    (hs : l.sum = 1) : charge ratio (A l) (B l) = 0 :=
  zero_charge_of_nonpos (four_sign hl hp hs)

private theorem split_ae :
    rowCost =ᵐ[law] {w : Sample | w.1 = 2}.indicator rowCost +
      {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  filter_upwards [compact_exhaustion] with w hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have hp : ∀ x ∈ lengths w.1 w.2 1, 0 ≤ x :=
    fun x hx => le_trans (by positivity) (hj.2.2 x hx)
  have h4 (h : w.1 = 3) : rowCost w = 0 := by
    have hn : (lengths w.1 w.2 1).length = 4 := by rw [lengths_count, h]
    rw [rowCost_eq, liftShape, rowShape, hn, ite_eq_left (by decide : 3 ≤ 4),
      four_cost hn hp (lengths_sum _ _ _), mul_zero]
  rcases lt_trichotomy w.1 2 with h | h | h
  · simp [Set.indicator, rowCost, h.ne, h.not_ge, show ¬4 ≤ w.1 by omega]
  · simp [Set.indicator, h]
  · by_cases he : w.1 = 3
    · simp [Set.indicator, h4 he]
    · simp [Set.indicator, h.ne', show 4 ≤ w.1 by omega]

/-- The contribution of exactly three factors. -/
def thirdCost := ∫ w in {w : Sample | w.1 = 2}, rowCost w ∂law

theorem rowCost_split : (∫ w, rowCost w ∂law) = thirdCost + shapeIntegral 1 highShape := by
  have h3 : MeasurableSet {w : Sample | w.1 = 2} := measurable_fst (measurableSet_singleton 2)
  have h5 : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  rw [integral_congr_ae split_ae, integral_add' (rowCost_integrable.indicator h3)
    (rowCost_integrable.indicator h5), integral_indicator h3, integral_indicator h5,
    high_cost, thirdCost]

/-- Full row budget from a third-layer bound and an integrable certificate
for the high layers. No numerical estimate is built into this statement. -/
theorem row_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r))
    {C D : ℝ} (hc : thirdCost ≤ C) (hd : (∫ u, G u ∂unitCube) ≤ D) :
    (∫ w, rowCost w ∂law) ≤ C + D := by
  rw [rowCost_split]
  exact add_le_add hc ((high_certificate hi h).trans hd)

open scoped ENNReal

def level (n : ℕ) := {w : Sample | w.1 = n}

theorem measurable_level (n : ℕ) : MeasurableSet (level n) :=
  measurable_fst (measurableSet_singleton n)

theorem level_measure (n : ℕ) :
    law.restrict (level n) = (cube n).map (Prod.mk n) := by
  have hm (i : ℕ) : Measurable (Prod.mk i : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext S hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter (measurable_level _)),
    tsum_eq_single n]
  · rw [Measure.map_apply (hm n) (hs.inter (measurable_level _)), Measure.map_apply (hm n) hs]
    congr 1
    ext r
    simp [level]
  · intro i hi
    rw [Measure.map_apply (hm i) (hs.inter (measurable_level _))]
    have he : Prod.mk i ⁻¹' (S ∩ level n) = ∅ := by ext r; simp [level, hi]
    rw [he, measure_empty]

/-- An individual simplex contribution in the original normalization. -/
def simplexMass (n : ℕ) (F : List ℝ → ℝ) :=
  (unordered n 1 (fun l => ENNReal.ofReal (F l))).toReal

theorem level_integral (n : ℕ) {F : List ℝ → ℝ} (hr : regularReal F)
    (hp : symmetricReal F) (hn : ∀ l, 0 ≤ F l)
    (hi : IntegrableOn (liftShape 1 F) (level n) law) :
    (∫ w in level n, liftShape 1 F w ∂law) = simplexMass n F := by
  let H := fun l => ENNReal.ofReal (F l)
  have hm : Regular H := fun {_} _ {_} hl => (hr hl).ennreal_ofReal
  have hs : Symmetric H := fun h => congrArg ENNReal.ofReal (hp h)
  have h₀ (w : Sample) : 0 ≤ liftShape 1 F w :=
    mul_nonneg (inv_nonneg.mpr (residual_nonneg zero_lt_one w)) (hn _)
  rw [← ENNReal.toReal_ofReal (integral_nonneg h₀), ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall h₀), simplexMass, ← symmetrization n zero_lt_one hm hs]
  congr 1
  have he : Measurable (fun w => ENNReal.ofReal (liftShape 1 F w)) := by
    apply measurable_from_prod_countable_right
    intro k
    exact ((residual_measurable k measurable_const measurable_id).inv.mul
      (hr (lengths_coords k measurable_const measurable_id))).ennreal_ofReal
  rw [level_measure, lintegral_map he (show Measurable (Prod.mk n : Stream → Sample)
    from measurable_const.prodMk measurable_id), ordered]
  exact lintegral_congr fun r => ENNReal.ofReal_mul
    (inv_nonneg.mpr (residual_nonneg zero_lt_one (n,r)))

def thirdDensity (l : List ℝ) := charge ratio (A l) (B l)

theorem third_simplex : thirdCost = simplexMass 2 thirdDensity := by
  have hr : regularReal thirdDensity := by
    intro α _ L hl
    have hA : Measurable fun u => A (L u) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun u => B (L u) := (regular_wave hl measurable_const).div_const _
    have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
      simp_rw [charge_eq]
      exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
        (secondMass_continuous ratio_ge continuous_fst continuous_snd)
    have h := hc.measurable.comp (hA.prodMk hB)
    simp only [Function.comp_def] at h
    exact h
  have hp : symmetricReal thirdDensity := by
    intro l k h
    simp only [thirdDensity, A, B, X, diff_perm _ h]
  have hn (l : List ℝ) : 0 ≤ thirdDensity l := by
    have h := masses_bound ratio_ge (A l) (B l)
    rw [thirdDensity, charge_eq]
    exact add_nonneg h.1 h.2.1
  have he : rowCost =ᵐ[law.restrict (level 2)] liftShape 1 thirdDensity := by
    filter_upwards [ae_restrict_mem (measurable_level 2)] with w hw
    have he : w.1 = 2 := hw
    rw [rowCost_eq, liftShape, rowShape, lengths_count,
      ite_eq_left (by omega : 3 ≤ w.1+1)]
    rfl
  exact (integral_congr_ae he).trans (level_integral 2 hr hp hn
    (Integrable.congr rowCost_integrable.integrableOn he))

theorem long_simplex (n : ℕ) :
    (∫ w in level n, wave V w ^ 2 ∂law) = simplexMass n (fun l => V l ^ 2) := by
  have hr : regularReal (fun l => V l ^ 2) := fun {_} _ {_} hl => (regular_V hl).pow_const 2
  have hp : symmetricReal (fun l => V l ^ 2) := by
    intro l k h
    simp only [V, rawV, X, Y, diff_perm _ h]
  have hi := (memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V
  have he : (fun w => wave V w ^ 2) = liftShape 1 (fun l => V l ^ 2) := by
    simp only [sq, wave_product]
  rw [he] at hi ⊢
  exact level_integral n hr hp (fun _ => sq_nonneg _) hi.integrableOn

theorem tail_from_four {f : Sample → ℝ} (hi : Integrable f law) :
    (∫ w in {w : Sample | 3 ≤ w.1}, f w ∂law) =
    (∫ w, f w ∂law) - ((∫ w in level 0, f w ∂law) + (∫ w in level 1, f w ∂law) +
      ∫ w in level 2, f w ∂law) := by
  let S := level 0 ∪ level 1 ∪ level 2
  have hm : MeasurableSet S :=
    ((measurable_level 0).union (measurable_level 1)).union (measurable_level 2)
  have h₀ : Disjoint (level 0) (level 1) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have h₁ : Disjoint (level 0 ∪ level 1) (level 2) := by
    rw [Set.disjoint_left]; intro w h h'; simp [level] at h h'; omega
  have he : {w : Sample | 3 ≤ w.1} = Sᶜ := by
    ext w
    simp only [S, level, mem_compl_iff, mem_union, mem_ofPred_eq]
    omega
  rw [he]
  have h := integral_add_compl hm hi
  conv_lhs at h => lhs; unfold S; rw [setIntegral_union h₁ (measurable_level 2) hi.integrableOn
    hi.integrableOn, setIntegral_union h₀ (measurable_level 1) hi.integrableOn hi.integrableOn]
  exact eq_sub_of_add_eq' h

/-- The column cost is obtained by subtracting exactly three explicit
simplex contributions from the full norm. -/
theorem longCost_split :
    (∫ w, longCost w ∂law) =
      K - (simplexMass 0 (fun l => V l ^ 2) + simplexMass 1 (fun l => V l ^ 2) +
        simplexMass 2 (fun l => V l ^ 2)) := by
  have hm : MeasurableSet {w : Sample | 3 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : longCost = {w : Sample | 3 ≤ w.1}.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases h : 3 ≤ w.1 <;> simp [longCost, Set.indicator, h]
  rw [he, integral_indicator hm, ← long_simplex, ← long_simplex, ← long_simplex, ← norm_V]
  exact tail_from_four ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V)

end SpectralChen.Shape
