import SpectralChen.IsometryCutoff
import SpectralChen.Isometry
import SpectralChen.Tangent

/-!
# Three-dimensional reduction of the high-layer cost

The three independent variables are fractions of the length still available.
The two conditional supports may be chosen independently on every fiber.
-/

noncomputable section
open MeasureTheory Set Filter
namespace SpectralChen.Shape
open Wave

def highShape (l : List ℝ) := if 5 ≤ l.length then charge ratio (A l) (B l) else 0

private theorem high_cut :
    liftShape 1 highShape = {w : Sample | 4 ≤ w.1}.indicator rowCost := by
  ext w
  rw [rowCost_eq, liftShape, highShape, lengths_count]
  by_cases hn : 4 ≤ w.1
  · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn), liftShape,
      rowShape, lengths_count, ite_eq_left (by omega : 5 ≤ w.1+1),
      ite_eq_left (by omega : 3 ≤ w.1+1)]
  · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
      ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]

private theorem regular_high : regularReal highShape := by
  intro α _ L hL
  have hm : Measurable (fun x => (L x).length) := by
    induction hL with
    | nil => exact measurable_const
    | cons _ _ ih => exact ih.add_const 1
  have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
  have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
  have hc : Continuous fun p : ℝ × ℝ => charge ratio p.1 p.2 := by
    simp_rw [charge_eq]
    exact (firstMass_continuous ratio_ge continuous_fst continuous_snd).add
      (secondMass_continuous ratio_ge continuous_fst continuous_snd)
  have hd := hc.measurable.comp (hA.prodMk hB)
  simp only [Function.comp_def] at hd
  exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hm) hd measurable_const

theorem high_cost :
    shapeIntegral 1 highShape = ∫ w in {w : Sample | 4 ≤ w.1}, rowCost w ∂law := by
  have hp : symmetricReal highShape := by
    intro l k h
    simp only [highShape, h.length_eq, A, B, X, diff_perm _ h]
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have hi : Integrable (liftShape 1 highShape) law := by
    rw [high_cut]
    exact rowCost_integrable.indicator hm
  rw [(symmetrization_signed zero_lt_one regular_high hp hi).2, high_cut, integral_indicator hm]

def highAB (l : List ℝ) := if 5 ≤ l.length then A l * B l else 0

theorem unordered_high_gram :
    shapeIntegral 1 highAB =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      (gramTable s x y z a b - massTable s x y z a * massTable s x y z b / s) / a
      ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hm : MeasurableSet {w : Sample | 4 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  have he : liftShape 1 highAB =
      {w : Sample | 4 ≤ w.1}.indicator (fun w => wave A w * wave B w) := by
    rw [wave_product]
    ext w
    rw [liftShape, highAB, lengths_count]
    by_cases hn : 4 ≤ w.1
    · rw [indicator_of_mem (show w ∈ {w : Sample | 4 ≤ w.1} from hn),
        liftShape, ite_eq_left (by omega : 5 ≤ w.1+1)]
    · rw [indicator_of_notMem (show w ∉ {w : Sample | 4 ≤ w.1} from hn),
        ite_eq_right (by omega : ¬ 5 ≤ w.1+1), mul_zero]
  have hi : Integrable (liftShape 1 highAB) law := by
    rw [he]
    exact (mem_A.integrable_mul mem_B).indicator hm
  have hp : symmetricReal highAB := by
    intro l k h
    simp only [highAB, h.length_eq, A, B, X, diff_perm _ h]
  have hr : regularReal highAB := by
    intro α _ L hL
    have hL' : Measurable (fun x => (L x).length) := by
      induction hL with
      | nil => exact measurable_const
      | cons _ _ ih => exact ih.add_const 1
    have hA : Measurable fun x => A (L x) := (regular_wave hL measurable_const).div_const _
    have hB : Measurable fun x => B (L x) := (regular_wave hL measurable_const).div_const _
    exact Measurable.ite (measurableSet_le (measurable_const (a := (5:ℕ))) hL') (hA.mul hB)
      measurable_const
  rw [(symmetrization_signed zero_lt_one hr hp hi).2, he, integral_indicator hm,
    ← high_gram a a_pos.le b_pos.le]
  apply integral_congr_ae
  filter_upwards with w
  rw [step_observation zero_lt_one a_pos.le, step_observation zero_lt_one b_pos.le,
    wave, wave, A, B, div_mul_div_comm, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le, div_mul_div_comm]
  ring

def conditioned (s x y z t : ℝ) (w : Sample) := markedWave s x y z t w / Real.sqrt a

def fiberCharge (τ d s x y z : ℝ) (w : Sample) :=
  charge τ (conditioned s x y z a w) (conditioned s x y z d w)

def fiberCost (s x y z : ℝ) (w : Sample) :=
  charge ratio (conditioned s x y z a w) (conditioned s x y z b w)

def fiberMean (s x y z : ℝ) :=
  ∫ w in {w : Sample | 1 ≤ w.1}, fiberCost s x y z w ∂law

theorem conditioned_mem {s : ℝ} (hs : 0 < s) (x y z t : ℝ) :
    MemLp (conditioned s x y z t) 2 law := by
  have h := (observation_mem hs (markedProfile s x y z t)).const_mul (Real.sqrt a)⁻¹
  exact h.ae_eq (Eventually.of_forall fun w => by
    rw [marked_observation hs, conditioned, div_eq_inv_mul])

theorem conditioned_measurable (s x y z t : ℝ) : Measurable (conditioned s x y z t) := by
  apply measurable_from_prod_countable_right
  intro n
  have hl : Coordinates (fun r : Stream => x::y::z::lengths n r s) :=
    .cons measurable_const (.cons measurable_const (.cons measurable_const
      (lengths_coords n measurable_const measurable_id)))
  exact ((regular_wave hl (measurable_const (a := t))).div
    (residual_measurable n (measurable_const (a := s)) measurable_id).sqrt).div_const _

theorem fiberCharge_integrable {τ s : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCharge τ d s x y z) law := by
  have h (t : ℝ) := conditioned_mem hs x y z t
  exact charge_integrable hτ (conditioned_measurable s x y z a)
    (conditioned_measurable s x y z d)
    ((memLp_two_iff_integrable_sq (h a).aestronglyMeasurable).mp (h a))
    ((memLp_two_iff_integrable_sq (h d).aestronglyMeasurable).mp (h d))

theorem fiber_integrable {s : ℝ} (hs : 0 < s) (x y z : ℝ) :
    Integrable (fiberCost s x y z) law :=
  fiberCharge_integrable b ratio_ge hs x y z

theorem high_cost_table :
    shapeIntegral 1 highShape =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      fiberMean (1-x-y-z) x y z ∂seg 1 ∂seg 1 ∂seg 1 := by
  rw [high_cost, three_marks_signed rowCost_integrable.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with v hv
  apply integral_congr_ae
  filter_upwards [ae_interior 1] with r hr
  unfold fiberMean
  apply integral_congr_ae
  filter_upwards with w
  have hA (t : ℝ) (ht : 0 ≤ t) (p : Sample) :
      wave (fun l => X l t / Real.sqrt a) p = observe 1 p (stepClass 1 t) / Real.sqrt a := by
    rw [wave, step_observation zero_lt_one ht]
    ring
  rw [rowCost, ite_eq_left (by simp [prepend] :
    2 ≤ (prepend x (prepend v (prepend r w))).1)]
  unfold A B
  rw [hA a a_pos.le, hA b b_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w a_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w b_pos.le]
  rfl

def evenTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u - reverseTable s x y z t u) / (2*a)

def oddTable (s x y z t u : ℝ) :=
  (gramTable s x y z t u + reverseTable s x y z t u) / (2*a) -
    massTable s x y z t * massTable s x y z u / (a*s)

def supportAt (τ d p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH τ p * (tangentU τ p ^ 2 * Q a a + 2 * tangentU τ p * Q a d + Q d d)

def supportValue (p : ℝ) (Q : ℝ → ℝ → ℝ) :=
  tangentH ratio p * (tangentU ratio p ^ 2 * Q a a + 2 * tangentU ratio p * Q a b + Q b b)

private theorem product_eq (s x y z t u : ℝ) (w : Sample) :
    markedProduct s x y z a t u w =
      conditioned s x y z t w * conditioned s x y z u w := by
  rw [markedProduct, conditioned, conditioned, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]

theorem tangent_average_at {τ s x y z p : ℝ} (d : ℝ) (hτ : 1 ≤ τ) (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCharge τ d s x y z w ∂law) ≤ supportAt τ d p Q := by
  let P := markedProduct s x y z a
  let U := tangentU τ p
  let H := tangentH τ p
  have hi (t u : ℝ) : Integrable (P t u) (law.restrict S) := by
    have he : P t u = fun w => conditioned s x y z t w * conditioned s x y z u w :=
      funext (product_eq _ _ _ _ _ _)
    rw [he]
    exact ((conditioned_mem hs x y z t).integrable_mul
      (conditioned_mem hs x y z u)).integrableOn
  have h1 := (hi a a).const_mul (U^2)
  have h2 := (hi a d).const_mul (2*U)
  have h3 := hi d d
  have h4 := ((h1.add h2).add h3).const_mul H
  refine (integral_mono (fiberCharge_integrable d hτ hs x y z).integrableOn h4 ?_).trans_eq ?_
  · intro w
    simp only [Pi.add_apply, P, product_eq, fiberCharge]
    refine (tangent_charge hτ hp _ _).trans_eq ?_
    unfold U H
    ring
  · rw [integral_const_mul, integral_add' (h1.add h2) h3, integral_add' h1 h2,
      integral_const_mul, integral_const_mul]
    unfold P
    rw [hQ, hQ, hQ]
    rfl

theorem tangent_average {s x y z p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (S : Set Sample) (Q : ℝ → ℝ → ℝ)
    (hQ : ∀ t u, (∫ w in S, markedProduct s x y z a t u w ∂law) = Q t u) :
    (∫ w in S, fiberCost s x y z w ∂law) ≤ supportValue p Q :=
  tangent_average_at b ratio_ge hs hp S Q hQ

theorem fiber_split {F : Sample → ℝ} (hi : Integrable F law) :
    (∫ w in {w : Sample | 1 ≤ w.1}, F w ∂law) =
    (∫ w in negativeParity, F w ∂law) + (∫ w in positiveTail, F w ∂law) := by
  have he : {w : Sample | 1 ≤ w.1} = negativeParity ∪ positiveTail := by
    ext w
    simp only [mem_union, negativeParity, positiveTail, mem_compl_iff, Set.mem_sdiff,
      positiveParity, mem_ofPred_eq, Nat.one_le_iff_ne_zero]
    by_cases hw : w.1 = 0
    · simp [hw]
    · simp only [hw, not_false_eq_true, and_true]
      exact iff_of_true hw (Classical.em _).symm
  have hd : Disjoint positiveTail negativeParity :=
    disjoint_left.mpr fun _ hw h' => h' hw.1
  rw [he, union_comm,
    setIntegral_union hd measurable_positive.compl hi.integrableOn hi.integrableOn, add_comm]

/-- The two touching parameters can be selected independently at each point. -/
theorem fiber_bound {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (x y z : ℝ) :
    fiberMean s x y z ≤ supportValue p (evenTable s x y z) +
      supportValue q (oddTable s x y z) := by
  rw [fiberMean, fiber_split (fiber_integrable hs x y z)]
  exact add_le_add
    (tangent_average hs hp _ _ (three_even hs x y z a))
    (tangent_average hs hq _ _ (three_odd hs x y z a))

theorem fiber_nonneg (s x y z : ℝ) : 0 ≤ fiberMean s x y z := by
  apply integral_nonneg
  intro w
  have h := masses_bound ratio_ge (conditioned s x y z a w) (conditioned s x y z b w)
  rw [fiberCost, charge_eq]
  exact add_nonneg h.1 h.2.1

abbrev unitCube := (seg 1).prod ((seg 1).prod (seg 1))

/-- An integrable majorant certified on the open unit cube suffices. The
support points can change from cell to cell and need no measurable selection. -/
theorem high_certificate {G : ℝ × ℝ × ℝ → ℝ} (hi : Integrable G unitCube)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      ∃ p > 0, ∃ q > 0, supportValue p (evenTable s x y z) +
        supportValue q (oddTable s x y z) ≤ G (x,v,r)) :
    shapeIntegral 1 highShape ≤ ∫ u, G u ∂unitCube := by
  rw [high_cost_table, unitCube, integral_prod G hi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    integral_nonneg fun v => integral_nonneg fun r => fiber_nonneg _ _ _ _) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae, ae_interior 1] with x hix hx
  rw [integral_prod _ hix]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v =>
    integral_nonneg fun r => fiber_nonneg _ _ _ _) hix.integral_prod_left ?_
  filter_upwards [hix.prod_right_ae, ae_interior 1] with v hiv hv
  refine integral_mono_of_nonneg (Eventually.of_forall fun r => fiber_nonneg _ _ _ _) hiv ?_
  filter_upwards [ae_interior 1] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  obtain ⟨p,hp,q,hq,hpq⟩ := h x hx v hv r hr
  exact (fiber_bound hs hp hq _ _ _).trans hpq

end SpectralChen.Shape
