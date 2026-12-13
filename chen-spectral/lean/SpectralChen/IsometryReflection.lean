import SpectralChen.IsometryCore
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflection and projections onto residual factor parities

The sample depth is one less than the factor count. Consequently the negative
eigenspace of reflection corresponds to odd depth and even factor count.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace SpectralChen.Shape

variable {z : ℝ}

theorem reversing (z : ℝ) : MeasurePreserving (fun t => z-t) (seg z) (seg z) := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left z
  refine ⟨hp.measurable, ?_⟩
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := 0) (b := z))
  have he : (fun t => z-t) ⁻¹' Ioc 0 z = Ico 0 z := by
    ext t
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h' <;> constructor <;> linarith
  rw [hp.map_eq, he, restrict_Ico_eq_restrict_Ioc] at h
  exact h.symm

/-- Reversal of the interval as a linear isometry. -/
def reflect (z : ℝ) : Profile z →ₗᵢ[ℝ] Profile z :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (reversing z)

theorem reflect_twice (f : Profile z) : reflect z (reflect z f) = f := by
  change Lp.compMeasurePreserving _ (reversing z) (Lp.compMeasurePreserving _ (reversing z) f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (fun t => z-t) ∘ (fun t => z-t) = id := by ext; simp
  simp only [he, Lp.compMeasurePreserving_id_apply]

theorem reflect_step (z t : ℝ) :
    reflect z (stepClass z t) = stepClass z z - stepClass z (z-t) := by
  apply Lp.ext
  have h₀ : ∀ᵐ u ∂seg z, u ≠ z-t := by rw [ae_iff]; simp
  have h₁ : ⇑(reflect z (stepClass z t)) =ᵐ[seg z] step t ∘ (fun u => z-u) :=
    (Lp.toLp_compMeasurePreserving (step_mem z t) (reversing z)).symm ▸
      ((step_mem z t).comp_measurePreserving (reversing z)).coeFn_toLp
  filter_upwards [h₀, h₁, Lp.coeFn_sub (stepClass z z) (stepClass z (z-t)),
    (step_mem z z).coeFn_toLp, (step_mem z (z-t)).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc] with u hu h1 h2 h3 h4 h5
  unfold stepClass at *
  rw [h1, h2, Pi.sub_apply, h3, h4]
  simp only [Function.comp_apply, step, Set.indicator, mem_Iic, ite_eq_left h5.2]
  split_ifs <;> first | linarith | exfalso; apply hu; linarith

theorem reflected_primitive (t : ℝ) (f : Profile z) :
    ⟪stepClass z t, reflect z f⟫ =
      ⟪stepClass z z, f⟫ - ⟪stepClass z (z-t), f⟫ := by
  rw [← (reflect z).inner_map_map (stepClass z t) (reflect z f), reflect_twice,
    reflect_step, inner_sub_left]

private theorem stopped_reverse (n : ℕ) (r : Stream) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℝ → ℝ} {c e : ℝ} (h : ∀ t ∈ Icc 0 s, B t = c + e * A (s-t)) :
    stopped n r s B = (-e) * (-1 : ℝ)^n * stopped n r s A := by
  induction n generalizing r s A B c e with
  | zero =>
    rw [stopped, stopped, h s ⟨hs,le_rfl⟩, h 0 ⟨le_rfl,hs⟩, sub_self, sub_zero]
    simp only [smul_eq_mul]
    ring
  | succ n ih =>
    let x := s * clip (r 0)
    have hx : 0 ≤ x := mul_nonneg hs (le_min (le_max_right _ _) zero_le_one)
    have hx' : x ≤ s := mul_le_of_le_one_right hs (min_le_right _ _)
    have hd : ∀ t ∈ Icc 0 (s-x), B t - B (t+x) =
        0 + (-e) * (A (s-x-t) - A (s-x-t+x)) := by
      intro t ht
      rw [h t ⟨ht.1, ht.2.trans (sub_le_self _ hx)⟩,
        h (t+x) ⟨add_nonneg ht.1 hx, le_sub_iff_add_le.mp ht.2⟩,
        show s-x-t+x = s-t by ring, show s-(t+x) = s-x-t by ring]
      ring
    rw [stopped, stopped, ih _ (sub_nonneg.mpr hx') (A := fun t => A t - A (t+x))
      (B := fun t => B t - B (t+x)) hd, pow_succ]
    unfold x
    ring

theorem observe_reflect (hz : 0 < z) (w : Sample) (f : Profile z) :
    observe z w (reflect z f) = (-1 : ℝ)^w.1 * observe z w f := by
  rw [observe_apply, observe_apply]
  have h := stopped_reverse w.1 w.2 hz.le (A := fun t => ⟪stepClass z t, f⟫)
    (B := fun t => ⟪stepClass z t, reflect z f⟫) (c := ⟪stepClass z z, f⟫) (e := -1)
    (fun t _ => by rw [reflected_primitive]; ring)
  simpa only [neg_neg, one_mul] using h

/-- Unnormalized first moment on the entire interval. -/
def mass (f : Profile z) := ⟪stepClass z z, f⟫

theorem terminal_inner (hz : 0 < z) (f : Profile z) :
    observe z (0,0) f = mass f / Real.sqrt z := by
  have he : stepClass z 0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
      ← isometry hz, step_gram hz le_rfl le_rfl, min_eq_right hz.le, min_self]
  simp only [observe_apply, stopped, he, inner_zero_left, sub_zero,
    smul_eq_mul, mass, div_eq_mul_inv, mul_comm]

/-- Even residual depth means an odd residual factor count, including the singleton. -/
def positiveParity := {w : Sample | Even w.1}
def negativeParity := positiveParityᶜ
def positiveTail := positiveParity \ {w : Sample | w.1 = 0}

theorem measurable_positive : MeasurableSet positiveParity :=
  measurable_fst (to_countable {n : ℕ | Even n}).measurableSet

theorem projection_pos (hz : 0 < z) (f g : Profile z) :
    (∫ w in positiveParity, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ + ⟪f,reflect z g⟫) / 2 := by
  have h (v : Profile z) : Integrable (fun w => observe z w f * observe z w v) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz v)
  rw [← integral_indicator measurable_positive, ← isometry hz, ← isometry hz f (reflect z g),
    ← integral_add (h g) (h _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Set.indicator, positiveParity, mem_ofPred_eq, observe_reflect hz,
    neg_one_pow_eq_ite]
  by_cases hw : Even w.1 <;> simp [hw]

/-- Projection onto even residual factor counts. -/
theorem projection_even (hz : 0 < z) (f g : Profile z) :
    (∫ w in negativeParity, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ - ⟪f,reflect z g⟫) / 2 := by
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have h := integral_add_compl measurable_positive hi
  rw [projection_pos hz, isometry hz] at h
  unfold negativeParity
  linarith only [h]

/-- Projection onto odd residual factor counts after removing the singleton. -/
theorem projection_odd (hz : 0 < z) (f g : Profile z) :
    (∫ w in positiveTail, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ + ⟪f,reflect z g⟫) / 2 - mass f * mass g / z := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have hs : {w : Sample | w.1 = 0} ⊆ positiveParity := by
    intro w hw
    change Even w.1
    rw [show w.1 = 0 from hw]
    exact Even.zero
  rw [positiveTail, setIntegral_sdiff hm hi.integrableOn hs, projection_pos hz, singleton_mass,
    integral_dirac, terminal_inner hz, terminal_inner hz, div_mul_div_comm, ← sq, Real.sq_sqrt hz.le]

end SpectralChen.Shape
