import SpectralChen.IsometryReflection

/-!
# Three marked factors

The eight subsets are encoded by triples of booleans. Their Gram tables are
finite sums of interval lengths. The projection identities evaluate all
residual layers simultaneously, with parity and the singleton removed.
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SpectralChen.Shape

variable {s : ℝ}

private theorem step_pair (hs : 0 < s) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    ⟪stepClass s a,stepClass s b⟫ = min a b := by
  rw [← isometry hs, step_gram hs ha.1 hb.1, min_eq_right ha.2]

private theorem reverse_pair (hs : 0 < s) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    ⟪stepClass s a,reflect s (stepClass s b)⟫ = max (a+b-s) 0 := by
  rw [reflect_step, inner_sub_right, step_pair hs ha ⟨hs.le,le_rfl⟩,
    step_pair hs ha ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩, min_eq_left ha.2]
  simp only [max_def, min_def]
  split_ifs <;> linarith

abbrev Mask := Bool × Bool × Bool

def weight (j : Mask) : ℝ :=
  (if j.1 then -1 else 1) * (if j.2.1 then -1 else 1) * (if j.2.2 then -1 else 1)

def shifted (x y z t : ℝ) (j : Mask) : ℝ :=
  t - (if j.1 then x else 0) - (if j.2.1 then y else 0) - (if j.2.2 then z else 0)

def cut (s x y z t : ℝ) (j : Mask) := min s (max (shifted x y z t j) 0)

theorem cut_mem (hs : 0 < s) (x y z t : ℝ) (j : Mask) : cut s x y z t j ∈ Icc 0 s :=
  ⟨le_min hs.le (le_max_right _ _), min_le_left _ _⟩

def markedProfile (s x y z t : ℝ) : Profile s :=
  ∑ j : Mask, weight j • stepClass s (cut s x y z t j)

def massTable (s x y z t : ℝ) :=
  ∑ j : Mask, weight j * cut s x y z t j

def gramTable (s x y z t u : ℝ) :=
  ∑ j : Mask, ∑ k : Mask, weight j * weight k * min (cut s x y z t j) (cut s x y z u k)

def reverseTable (s x y z t u : ℝ) :=
  ∑ j : Mask, ∑ k : Mask,
    weight j * weight k * max (cut s x y z t j + cut s x y z u k - s) 0

theorem marked_mass (hs : 0 < s) (x y z t : ℝ) :
    mass (markedProfile s x y z t) = massTable s x y z t := by
  rw [mass, markedProfile, inner_sum, massTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := cut_mem hs x y z t j
  rw [real_inner_smul_right, step_pair hs ⟨hs.le,le_rfl⟩ hj, min_eq_right hj.2]

theorem marked_gram (hs : 0 < s) (x y z t u : ℝ) :
    ⟪markedProfile s x y z t, markedProfile s x y z u⟫ = gramTable s x y z t u := by
  rw [markedProfile, markedProfile, sum_inner, gramTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    step_pair hs (cut_mem hs _ _ _ _ _) (cut_mem hs _ _ _ _ _), mul_assoc]

theorem marked_reverse (hs : 0 < s) (x y z t u : ℝ) :
    ⟪markedProfile s x y z t, reflect s (markedProfile s x y z u)⟫ =
    reverseTable s x y z t u := by
  rw [markedProfile, markedProfile, map_sum, sum_inner, reverseTable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    reverse_pair hs (cut_mem hs _ _ _ _ _) (cut_mem hs _ _ _ _ _), mul_assoc]

/-- Read a threshold after clipping it to the residual interval. -/
theorem trimmed_observation (hs : 0 < s) (t : ℝ) (w : Sample) :
    observe s w (stepClass s (min s (max t 0))) =
      Wave.X (lengths w.1 w.2 s) t / Real.sqrt (residual w.1 w.2 s) := by
  unfold Wave.X
  rw [observe_apply, ← stopped_difference _ _ _ _ Wave.ramp]
  apply stopped_congr _ _ hs.le (c := max t 0)
  intro a ha
  rw [step_pair hs ha ⟨le_min hs.le (le_max_right _ _), min_le_left _ _⟩,
      ← min_assoc, min_eq_left ha.2]
  have ha' := ha.1
  unfold Wave.ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

def markedWave (s x y z t : ℝ) (w : Sample) :=
  Wave.X (x :: y :: z :: lengths w.1 w.2 s) t / Real.sqrt (residual w.1 w.2 s)

theorem marked_observation (hs : 0 < s) (x y z t : ℝ) (w : Sample) :
    observe s w (markedProfile s x y z t) = markedWave s x y z t w := by
  simp only [markedProfile, map_sum, map_smul, cut, trimmed_observation hs, smul_eq_mul]
  simp only [Mask, Fintype.sum_prod_type, Fintype.sum_bool, weight, shifted, Bool.false_eq_true,
    ite_true, ite_false, sub_zero, markedWave, Wave.X, Wave.diff]
  ring

/-- Normalized covariance density of two thresholds, after the three marks. -/
def markedProduct (s x y z a t u : ℝ) (w : Sample) :=
  markedWave s x y z t w * markedWave s x y z u w / a

theorem three_even (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in negativeParity, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u - reverseTable s x y z t u) / (2*a) := by
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, projection_even hs, marked_gram hs, marked_reverse hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem three_odd (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in positiveTail, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u + reverseTable s x y z t u) / (2*a) -
      massTable s x y z t * massTable s x y z u / (a*s) := by
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, projection_odd hs, marked_gram hs, marked_reverse hs,
    marked_mass hs, marked_mass hs, sub_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem three_covariance (hs : 0 < s) (x y z a t u : ℝ) :
    (∫ w in {w : Sample | w.1 ≠ 0}, markedProduct s x y z a t u w ∂law) =
    (gramTable s x y z t u - massTable s x y z t * massTable s x y z u / s) / a := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have h (f g : Profile s) :
      (∫ w in {w : Sample | w.1 ≠ 0}, observe s w f * observe s w g ∂law) =
      ⟪f,g⟫ - mass f * mass g / s := by
    have hi : Integrable (fun w => observe s w f * observe s w g) law :=
      (observation_mem hs f).integrable_mul (observation_mem hs g)
    have he := integral_add_compl hm hi
    rw [singleton_mass, integral_dirac, terminal_inner hs, terminal_inner hs,
      div_mul_div_comm, ← sq, Real.sq_sqrt hs.le, isometry hs] at he
    exact eq_sub_of_add_eq' he
  simp only [markedProduct, ← marked_observation hs]
  rw [integral_div, h, marked_gram hs, marked_mass hs, marked_mass hs]

open scoped ENNReal

theorem measurable_prepend (u : ℝ) : Measurable (prepend u) :=
  (measurable_fst.add_const 1).prodMk
    (measurable_push.comp (measurable_const.prodMk measurable_snd))

private theorem unmark (d : ℕ) {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w in {w : Sample | d+1 ≤ w.1}, F w ∂law) =
    ∫⁻ u, ∫⁻ w in {w : Sample | d ≤ w.1}, F (prepend u w) ∂law ∂seg 1 := by
  have hm (n : ℕ) : MeasurableSet {w : Sample | n ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  rw [← lintegral_indicator (hm _), restart (hf.indicator (hm _))]
  simp only [Set.indicator, mem_ofPred_eq, show ¬ d+1 ≤ 0 by omega, ite_false, zero_add]
  apply lintegral_congr
  intro u
  rw [← lintegral_indicator (hm _)]
  simp only [Set.indicator, mem_ofPred_eq, prepend, add_le_add_iff_right]
  apply lintegral_congr
  intro w
  by_cases hw : d ≤ w.1 <;> simp [hw]

/-- Three ordered marks in relative-length coordinates. Depth at least four
means at least five factors. The remainder has at least two factors. -/
theorem three_marks {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w in {w : Sample | 4 ≤ w.1}, F w ∂law) =
    ∫⁻ u, ∫⁻ v, ∫⁻ r, ∫⁻ w in {w : Sample | 1 ≤ w.1},
      F (prepend u (prepend v (prepend r w))) ∂law ∂seg 1 ∂seg 1 ∂seg 1 := by
  rw [unmark 3 hf]
  apply lintegral_congr
  intro u
  have hu : Measurable (fun w => F (prepend u w)) := hf.comp (measurable_prepend u)
  rw [unmark 2 hu]
  apply lintegral_congr
  intro v
  exact unmark 1 (hu.comp (measurable_prepend v))

theorem lengths_prepend (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (w : Sample) :
    lengths (prepend u w).1 (prepend u w).2 s =
      s*u :: lengths w.1 w.2 (s-s*u) := by
  simp only [prepend, lengths, push, clip, max_eq_left hu.1, min_eq_left hu.2]

theorem residual_prepend (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (w : Sample) :
    residual (prepend u w).1 (prepend u w).2 s = residual w.1 w.2 (s-s*u) := by
  simp only [prepend, residual, push, clip, max_eq_left hu.1, min_eq_left hu.2]

theorem three_wave {u v r : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (w : Sample) {t : ℝ} (ht : 0 ≤ t) :
    let x := u
    let y := (1-x)*v
    let z := (1-x-y)*r
    observe 1 (prepend u (prepend v (prepend r w))) (stepClass 1 t) =
      markedWave (1-x-y-z) x y z t w := by
  simp only [step_observation zero_lt_one ht, lengths_prepend _ hu, lengths_prepend _ hv,
    lengths_prepend _ hr, residual_prepend _ hu, residual_prepend _ hv,
    residual_prepend _ hr, one_mul, markedWave]

instance : SFinite law := by unfold law; infer_instance

private theorem prepend_joint : Measurable (Function.uncurry prepend) :=
  ((measurable_fst.comp measurable_snd).add_const 1).prodMk
    (measurable_push.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- A change of measure, valid also for observables which are merely
integrable for the restricted law. -/
theorem tail_law (d : ℕ) :
    law.restrict {w : Sample | d+1 ≤ w.1} =
    ((seg 1).prod (law.restrict {w : Sample | d ≤ w.1})).map (Function.uncurry prepend) := by
  rw [Measure.ext_iff_lintegral]
  intro f hf
  rw [lintegral_map hf prepend_joint, unmark d hf]
  exact (lintegral_prod _ (hf.comp prepend_joint).aemeasurable).symm

private theorem signed_unmark (d : ℕ) {f : Sample → ℝ}
    (hf : IntegrableOn f {w : Sample | d+1 ≤ w.1} law) :
    (∫ w in {w : Sample | d+1 ≤ w.1}, f w ∂law) =
      (∫ u, ∫ w in {w : Sample | d ≤ w.1}, f (prepend u w) ∂law ∂seg 1) ∧
    ∀ᵐ u ∂seg 1, IntegrableOn (fun w => f (prepend u w)) {w : Sample | d ≤ w.1} law := by
  rw [IntegrableOn, tail_law] at hf
  have hi := (integrable_map_measure hf.aestronglyMeasurable
    prepend_joint.aemeasurable).mp hf
  refine ⟨?_, hi.prod_right_ae⟩
  rw [tail_law, integral_map prepend_joint.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

/-- The three-mark identity for signed, integrable observables on the high layers. -/
theorem three_marks_signed {f : Sample → ℝ}
    (hf : IntegrableOn f {w : Sample | 4 ≤ w.1} law) :
    (∫ w in {w : Sample | 4 ≤ w.1}, f w ∂law) =
    ∫ u, ∫ v, ∫ r, ∫ w in {w : Sample | 1 ≤ w.1},
      f (prepend u (prepend v (prepend r w))) ∂law ∂seg 1 ∂seg 1 ∂seg 1 := by
  refine (signed_unmark 3 hf).1.trans (integral_congr_ae ?_)
  filter_upwards [(signed_unmark 3 hf).2] with u hu
  refine (signed_unmark 2 hu).1.trans (integral_congr_ae ?_)
  filter_upwards [(signed_unmark 2 hu).2] with v hv
  exact (signed_unmark 1 hv).1

/-- Integrated finite table for the signed covariance of all layers with at
least five factors. The three integration variables are fractions of the
remaining length. -/
theorem high_gram (a : ℝ) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (∫ w in {w : Sample | 4 ≤ w.1},
      observe 1 w (stepClass 1 t) * observe 1 w (stepClass 1 b) / a ∂law) =
    ∫ x, ∫ v, ∫ r,
      let y := (1-x)*v
      let z := (1-x-y)*r
      let s := 1-x-y-z
      (gramTable s x y z t b - massTable s x y z t * massTable s x y z b / s) / a
      ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hi : Integrable (fun w =>
      observe 1 w (stepClass 1 t) * observe 1 w (stepClass 1 b)) law :=
    (observation_mem zero_lt_one _).integrable_mul (observation_mem zero_lt_one _)
  have hu : ∀ᵐ u ∂seg 1, u ∈ Ioo (0:ℝ) 1 := by
    rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine (three_marks_signed (hi.div_const a).integrableOn).trans (integral_congr_ae ?_)
  filter_upwards [hu] with x hx
  apply integral_congr_ae
  filter_upwards [hu] with v hv
  apply integral_congr_ae
  filter_upwards [hu] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  have hset : {w : Sample | 1 ≤ w.1} = {w : Sample | w.1 ≠ 0} := by
    ext w; exact Nat.one_le_iff_ne_zero
  rw [← three_covariance hs, hset]
  apply integral_congr_ae
  filter_upwards with w
  rw [three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w ht,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w hb]
  rfl

end SpectralChen.Shape
