import SpectralChen.IsometryMarks
import SpectralChen.Differences

noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

def prepend (u : ℝ) (w : Sample) : Sample := (w.1+1, push (u,w.2))

/-- Removing one ordered mark, including the separate depth-zero contribution. -/
theorem restart {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, F w ∂law) = F (0,0) + ∫⁻ u, ∫⁻ w, F (prepend u w) ∂law ∂seg 1 := by
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (fun p : ℝ × Stream => F (n+1, push p)) :=
    hf.comp (measurable_const.prodMk measurable_push)
  have hrec (n : ℕ) : (∫⁻ w, F w ∂(cube (n+1)).map (Prod.mk (n+1))) =
      ∫⁻ u, ∫⁻ r, F (n+1, push (u,r)) ∂cube n ∂seg 1 := by
    have hF : Measurable (fun r => F (n+1,r)) := hf.comp (hmap _)
    rw [lintegral_map hf (hmap _), cube, lintegral_map hF measurable_push]
    exact lintegral_prod _ (hm n).aemeasurable
  have htail (u : ℝ) : (∫⁻ w, F (prepend u w) ∂law) =
      ∑' n, ∫⁻ r, F (n+1, push (u,r)) ∂cube n := by
    have hp : Measurable (prepend u) := by
      unfold prepend
      exact (measurable_fst.add_const 1).prodMk
        (measurable_push.comp (measurable_const.prodMk measurable_snd))
    rw [law, lintegral_sum_measure]
    exact tsum_congr fun n => lintegral_map (hf.comp hp) (hmap n)
  simp_rw [htail]
  rw [law, lintegral_sum_measure, tsum_eq_zero_add' CompleteLattice.summable,
    lintegral_map hf (hmap _), cube, lintegral_dirac]
  apply congrArg (F (0,0) + ·)
  simp_rw [hrec]
  exact (lintegral_tsum (f := fun n u => ∫⁻ r, F (n+1, push (u,r)) ∂cube n)
    fun n => (Measurable.lintegral_prod_right (f := fun u r => F (n+1, push (u,r)))
      (hm n)).aemeasurable).symm

theorem stopped_congr (n : ℕ) (r : Stream) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Icc 0 s, A t = B t + c) :
    stopped n r s A = stopped n r s B := by
  induction n generalizing r s A B c with
  | zero =>
    rw [stopped, stopped, h s ⟨hs, le_rfl⟩, h 0 ⟨le_rfl,hs⟩, add_sub_add_right_eq_sub]
  | succ n ih =>
    let x := s * clip (r 0)
    have hx : 0 ≤ x := mul_nonneg hs (le_min (le_max_right _ _) zero_le_one)
    have hx' : x ≤ s := mul_le_of_le_one_right hs (min_le_right _ _)
    apply ih _ (sub_nonneg.mpr hx') (c := 0)
    intro t ht
    change A t - A (t+x) = B t - B (t+x) + 0
    rw [h t ⟨ht.1, ht.2.trans (sub_le_self s hx)⟩,
      h (t+x) ⟨add_nonneg ht.1 hx, (le_sub_iff_add_le.mp ht.2)⟩]
    ring

theorem observe_mark {z u : ℝ} (hz : 0 < z) (hu : u ∈ Ioo (0:ℝ) 1)
    (w : Sample) (p : ℝ[X]) :
    observe z (prepend u w) (poly z p) =
    observe (z-z*u) w (poly (z-z*u) (p - taylor (z*u) p)) := by
  have hx := mul_pos hz hu.1
  have hx' := mul_lt_of_lt_one_right hz hu.2
  have he : clip u = u := min_eq_left (by rw [max_eq_left hu.1.le]; exact hu.2.le) |>.trans
    (max_eq_left hu.1.le)
  simp only [observe_apply, poly, step_inner, prepend, stopped, push, he]
  apply stopped_congr w.1 w.2 (sub_nonneg.mpr hx'.le)
    (c := -(∫ v in (0:ℝ)..z*u, p.eval v))
  intro t ht
  have ht' := le_sub_iff_add_le.mp ht.2
  rw [min_eq_right (ht.2.trans (sub_le_self _ hx.le)), min_eq_right ht',
      min_eq_right ht.2]
  simp only [seg, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le (add_nonneg ht.1 hx.le), eval_sub, taylor_eval]
  have h := p.continuous
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
      ((show Continuous (fun v => p.eval (v+z*u)) from
        h.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (fun v => p.eval v) (z*u), zero_add]
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (z*u) (μ := volume)) (h.intervalIntegrable _ (t+z*u))]

theorem observe_single {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (observe z (0,0) (poly z p))^2 = (∫ t, p.eval t ∂seg z)^2 / z := by
  simp only [observe_apply, poly, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hz.le, div_eq_mul_inv, mul_comm]

/-- The integral over all depths is computed first as an extended nonnegative
integral, so neither finiteness nor an interchange of signed series is assumed. -/
theorem energy_poly (p : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    (∫⁻ w, ENNReal.ofReal (observe z w (poly z p) ^ 2) ∂law) =
      ENNReal.ofReal (∫ t, p.eval t ^ 2 ∂seg z) := by
  induction p using Polynomial.degree_lt_wf.induction generalizing z with
  | h p ih =>
    by_cases hp : p = 0
    · have h0 : poly z 0 = 0 := by
        apply Lp.ext
        filter_upwards with t
        simp [poly]
      simp [hp, h0]
    let G := fun x => ∫ t, (p.eval t - p.eval (t+x)) ^ 2 ∂seg (z-x)
    have hn : 0 ≤ G := fun _ => integral_nonneg (fun _ => sq_nonneg _)
    have hg : Integrable (fun u => G (z*u)) (seg 1) := by
      have hi : IntervalIntegrable G volume 0 z :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
          (variance_integrable p.continuous)
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      simpa only [zero_div, div_self hz.ne'] using hi.comp_mul_left (c := z)
    have hscale : z * (∫ u, G (z*u) ∂seg 1) = ∫ x, G x ∂seg z := by
      simpa only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le hz.le,
        intervalIntegral.integral_of_le zero_le_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) G z
    have e : (∫ t, p.eval t ^ 2 ∂seg z) =
        (∫ t, p.eval t ∂seg z)^2 / z + ∫ u, G (z*u) ∂seg 1 := by
      apply mul_left_cancel₀ hz.ne'
      rw [variance hz.le p.continuous, mul_add, mul_div_cancel₀ _ hz.ne', hscale]
    rw [restart ((measurable_poly z p).pow_const 2).ennreal_ofReal, observe_single hz,
      e, ENNReal.ofReal_add (by positivity) (integral_nonneg fun u => hn (z*u)),
      ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun u => hn (z*u))]
    congr 1
    apply lintegral_congr_ae
    have hu : ∀ᵐ u ∂seg 1, u ∈ Ioo (0:ℝ) 1 := by
      rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hu] with u hu
    simp only [observe_mark hz hu]
    rw [ih (p - taylor (z*u) p)
      (degree_sub_lt_left (degree_taylor _ _).symm hp (leadingCoeff_taylor _ _).symm)
      (sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2))]
    simp only [G, eval_sub, taylor_eval]

private theorem polynomial_square {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    Integrable (fun w => (observe z w (poly z p))^2) law := by
  refine ⟨((measurable_poly z p).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
  rw [energy_poly p hz]
  exact ENNReal.ofReal_lt_top

private theorem polynomial_domain {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    MemLp (fun w => observe z w (poly z p)) 2 law :=
  (memLp_two_iff_integrable_sq (measurable_poly z p).aestronglyMeasurable).mpr
    (polynomial_square hz p)

private theorem polynomial_isometry {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (∫ w, (observe z w (poly z p))^2 ∂law) = ∫ t, (p.eval t)^2 ∂seg z := by
  have h := energy_poly p hz
  rw [← ofReal_integral_eq_lintegral_ofReal (polynomial_square hz p)
      (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using
    congrArg ENNReal.toReal h

variable {z : ℝ}

theorem observation_mem (hz : 0 < z) (f : Profile z) :
    MemLp (fun w => observe z w f) 2 law :=
  (extend_norm (observe z) (polynomial_domain hz) (polynomial_isometry hz) f).choose

/-- The full Gram matrix in ordered-mark coordinates. -/
theorem isometry (hz : 0 < z) (f g : Profile z) :
    (∫ w, observe z w f * observe z w g ∂law) = ⟪f,g⟫ :=
  extend_inner (observe z) (polynomial_domain hz) (polynomial_isometry hz) f g

theorem gram (hz : 0 < z) {f g : ℝ → ℝ} (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
      ∫ t, f t * g t ∂seg z :=
  (isometry hz _ _).trans (inner_integral hf hg)

/-- No constraint on the sum of the two thresholds is needed. -/
theorem step_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w, observe z w (stepClass z a) * observe z w (stepClass z b) ∂law) =
      min (min z a) b := by
  rw [isometry hz]
  unfold stepClass
  rw [← stepClass, step_inner]
  unfold step seg
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]
  exact max_eq_left (le_min (le_min hz.le ha) hb)

/-- Every projection onto a measurable collection of layers is contractive. -/
theorem projection_le (hz : 0 < z) (f : Profile z) (S : Set Sample) :
    (∫ w in S, (observe z w f)^2 ∂law) ≤ ‖f‖^2 := by
  have h := observation_mem hz f
  refine (setIntegral_le_integral
    ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h)
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  simp_rw [sq]
  exact (isometry hz f f).trans (by rw [real_inner_self_eq_norm_sq, sq])

/-- The finite-depth projections recover the full mixed inner product. -/
theorem truncations (hz : 0 < z) (f g : Profile z) :
    Tendsto (fun n : ℕ => ∫ w in {w : Sample | w.1 < n},
      observe z w f * observe z w g ∂law) atTop (𝓝 ⟪f,g⟫) := by
  let S := fun n : ℕ => {w : Sample | w.1 < n}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_fst measurable_const
  have hm : Monotone S := fun _ _ h _ hw => lt_of_lt_of_le hw h
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun w =>
    mem_iUnion.mpr ⟨w.1+1, Nat.lt_succ_self _⟩
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have he := tendsto_setIntegral_of_monotone hs hm (hi.integrableOn (s := ⋃ n, S n))
  rw [hu, setIntegral_univ, isometry hz] at he
  exact he



/-- The actual ordered list, including the final unsplit residual. -/
def lengths : ℕ → Stream → ℝ → List ℝ
  | 0, _, z => [z]
  | n+1, r, z =>
    let x := z * clip (r 0)
    x :: lengths n (fun i => r (i+1)) (z-x)

def residual : ℕ → Stream → ℝ → ℝ
  | 0, _, z => z
  | n+1, r, z => residual n (fun i => r (i+1)) (z - z * clip (r 0))

theorem lengths_sum (n : ℕ) (r : Stream) (z : ℝ) :
    (lengths n r z).sum = z := by
  induction n generalizing r z with
  | zero => simp [lengths]
  | succ n ih => simp only [lengths, List.sum_cons, ih]; ring

private theorem first_difference (x : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    Wave.diff (fun v => φ v - φ (v-x)) l t = Wave.diff φ (x :: l) t := by
  induction l generalizing t with
  | nil => simp only [Wave.diff]
  | cons y l ih =>
    rw [Wave.diff, ih, ih, ← Wave.diff, Wave.diff_perm _ (List.Perm.swap x y l)]

theorem stopped_difference (n : ℕ) (r : Stream) (z a : ℝ) (φ : ℝ → ℝ) :
    stopped n r z (fun t => -φ (a-t)) =
      Wave.diff φ (lengths n r z) a / Real.sqrt (residual n r z) := by
  induction n generalizing r z φ with
  | zero =>
    simp only [stopped, lengths, residual, Wave.diff, smul_eq_mul, sub_zero, div_eq_mul_inv]
    ring
  | succ n ih =>
    let x := z * clip (r 0)
    have h : (fun t => -φ (a-t) - -φ (a-(t+x))) =
        (fun t => -(φ (a-t) - φ (a-t-x))) := by
      ext t
      rw [← sub_sub]
      ring
    rw [stopped, h, ih _ _ (fun v => φ v - φ (v-x)), first_difference]
    rfl

theorem step_observation (hz : 0 < z) {a : ℝ} (ha : 0 ≤ a) (w : Sample) :
    observe z w (stepClass z a) =
      Wave.X (lengths w.1 w.2 z) a / Real.sqrt (residual w.1 w.2 z) := by
  unfold Wave.X
  rw [observe_apply, ← stopped_difference _ _ _ _ Wave.ramp]
  apply stopped_congr _ _ hz.le (c := a)
  intro t ht
  rw [← isometry hz, step_gram hz ht.1 ha, min_eq_right ht.2]
  unfold Wave.ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The ramp covariance identity, in ordered-mark coordinates. The reciprocal
of the last length is the singleton mass for that piece. -/
theorem ramp_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w : Sample, Wave.X (lengths w.1 w.2 z) a * Wave.X (lengths w.1 w.2 z) b /
      residual w.1 w.2 z ∂law) = min (min z a) b := by
  rw [← step_gram hz ha hb]
  apply integral_congr_ae
  filter_upwards with w
  have hn (n : ℕ) (r : Stream) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ residual n r s := by
    induction n generalizing r s with
    | zero => exact hs
    | succ n ih =>
      exact ih _ _ (sub_nonneg.mpr (mul_le_of_le_one_right hs (min_le_right _ _)))
  rw [step_observation hz ha, step_observation hz hb, div_mul_div_comm, ← sq,
    Real.sq_sqrt (hn _ _ _ hz.le)]


theorem singleton_mass : law.restrict {w : Sample | w.1 = 0} = Measure.dirac (0,0) := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext s hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter hm), tsum_eq_single 0]
  · rw [Measure.map_apply (hmap _) (hs.inter hm), cube, Measure.dirac_apply, Measure.dirac_apply]
    by_cases h : (0, (0 : Stream)) ∈ s
    · rw [indicator_of_mem (show (0 : Stream) ∈ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from ⟨h,rfl⟩),
        indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show (0 : Stream) ∉ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from
        fun h' => h h'.1), indicator_of_notMem h]
  · intro i hi
    rw [Measure.map_apply (hmap _) (hs.inter hm)]
    have he : Prod.mk i ⁻¹' (s ∩ {w : Sample | w.1 = 0}) = ∅ := by
      ext r
      simp [hi]
    rw [he, measure_empty]

theorem observe_terminal (hz : 0 < z) {f : ℝ → ℝ} (hf : MemLp f 2 (seg z)) :
    observe z (0,0) (hf.toLp _) = (∫ t, f t ∂seg z) / Real.sqrt z := by
  simp only [observe_apply, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The covariance carried by all residual shapes with at least two factors.
The removed rank-one term is precisely the depth-zero integral. -/
theorem covariance (hz : 0 < z) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w in {w : Sample | w.1 ≠ 0}, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
    (∫ t, f t * g t ∂seg z) - (∫ t, f t ∂seg z) * (∫ t, g t ∂seg z) / z := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hi : Integrable (fun w => observe z w (hf.toLp _) * observe z w (hg.toLp _)) law :=
    (observation_mem hz _).integrable_mul (observation_mem hz _)
  have h := integral_add_compl hm hi
  rw [singleton_mass, integral_dirac, observe_terminal hz, observe_terminal hz,
    div_mul_div_comm, ← sq, Real.sq_sqrt hz.le, gram hz hf hg] at h
  exact eq_sub_of_add_eq' h

end SpectralChen.Shape
