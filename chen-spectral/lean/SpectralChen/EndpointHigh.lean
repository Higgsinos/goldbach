import SpectralChen.EndpointBounds
import SpectralChen.IsometryHigh
import SpectralChen.CubatureMoments

/-!
# Unshifted high layers and the three marked lengths

The density below is for one ordering of the three marked lengths. The
conditional expectation includes all residual layers with at least two pieces.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Shape Wave Cubature

def mean (x y z : ℝ) :=
  ∫ w in {w : Sample | 1 ≤ w.1}, fiberCharge limitRatio b₀ (1-x-y-z) x y z w ∂law

def raw (x y z : ℝ) := 1 / ((1-x)*(1-x-y)) * mean x y z

theorem charge_pos (A B : ℝ) : 0 ≤ charge limitRatio A B := by
  have he := masses_bound limitRatio_ge A B
  rw [charge_eq]
  exact add_nonneg he.1 he.2.1

theorem mean_nonneg (x y z : ℝ) : 0 ≤ mean x y z :=
  integral_nonneg fun _ => charge_pos _ _

private theorem depth_measurable {α : Type} [MeasurableSpace α] (F : α × Sample → ℝ)
    (h : ∀ n, Measurable fun p : α × Shape.Stream => F (p.1,n,p.2)) : Measurable F := by
  have hf : Measurable (fun p : ℕ × (α × Shape.Stream) => F (p.2.1,p.1,p.2.2)) :=
    measurable_from_prod_countable_right h
  exact hf.comp (show Measurable (fun p : α × Sample => (p.2.1,p.1,p.2.2)) by fun_prop)

theorem measurable_conditioned {α : Type} [MeasurableSpace α] {s x y z : α → ℝ}
    (hs : Measurable s) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (t : ℝ) :
    Measurable fun p : α × Sample => conditioned (s p.1) (x p.1) (y p.1) (z p.1) t p.2 := by
  apply depth_measurable
  intro n
  simp only [conditioned, markedWave]
  have hl : Coordinates (fun p : α × Shape.Stream =>
      x p.1::y p.1::z p.1::Shape.lengths n p.2 (s p.1)) :=
    .cons (hx.comp measurable_fst) (.cons (hy.comp measurable_fst)
      (.cons (hz.comp measurable_fst) (lengths_coords n (hs.comp measurable_fst) measurable_snd)))
  exact ((regular_wave hl (measurable_const (a := t))).div
    (residual_measurable n (hs.comp measurable_fst) measurable_snd).sqrt).div_const (Real.sqrt a)

theorem measurable_mean {α : Type} [MeasurableSpace α] {x y z : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable fun p => mean (x p) (y p) (z p) := by
  have hs : Measurable (fun p => 1 - x p - y p - z p) := by fun_prop
  have h := measurable_conditioned hs hx hy hz
  have hf := measurable_charge_fn limitRatio_ge (h a) (h b₀)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem mean_bound {x y z p q : ℝ} (hs : 0 < 1-x-y-z) (hp : 0 < p) (hq : 0 < q) :
    mean x y z ≤ supportAt limitRatio b₀ p (evenTable (1-x-y-z) x y z) +
      supportAt limitRatio b₀ q (oddTable (1-x-y-z) x y z) := by
  rw [mean, fiber_split (fiberCharge_integrable b₀ limitRatio_ge hs x y z)]
  exact add_le_add
    (tangent_average_at b₀ limitRatio_ge hs hp _ _ (three_even hs x y z a))
    (tangent_average_at b₀ limitRatio_ge hs hq _ _ (three_odd hs x y z a))

theorem high_positive :
    ENNReal.ofReal high = ∫⁻ x, ∫⁻ v, ∫⁻ r,
      ENNReal.ofReal (mean x ((1-x)*v) ((1-x-(1-x)*v)*r)) ∂seg 1 ∂seg 1 ∂seg 1 := by
  have hb : Measurable (wave B₀) :=
    measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _
  have hm : Measurable cost₀ := measurable_charge_fn limitRatio_ge measurable_A hb
  rw [high, ofReal_integral_eq_lintegral_ofReal cost₀_integrable.integrableOn
    (Eventually.of_forall fun _ => charge_pos _ _), three_marks hm.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with v hv
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with r hr
  have hy := sub_pos.mpr (mul_lt_of_lt_one_right (sub_pos.mpr hx.2) hv.2)
  have hs := sub_pos.mpr (mul_lt_of_lt_one_right hy hr.2)
  rw [mean, ofReal_integral_eq_lintegral_ofReal
    (fiberCharge_integrable b₀ limitRatio_ge hs _ _ _).integrableOn
    (Eventually.of_forall fun _ => charge_pos _ _)]
  apply lintegral_congr
  intro w
  unfold cost₀ A B₀
  rw [wave_X a a a_pos.le, wave_X b₀ a b₀_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w a_pos.le,
    three_wave (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hr) w b₀_pos.le]
  rfl

theorem measurable_raw : Measurable (fun r : Shape.Stream => raw (r 0) (r 1) (r 2)) :=
  (show Measurable (fun r : Shape.Stream => 1 / ((1-r 0)*(1-r 0-r 1))) by fun_prop).mul
    (measurable_mean (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _))

theorem raw_nonneg {r : Shape.Stream} (hr : r ∈ inside 3 1) :
    0 ≤ raw (r 0) (r 1) (r 2) := by
  have ht := hr.2
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero] at ht
  have hp (i : Fin 4) : 0 < r i.val := hr.1 i
  have h₁ : 0 < r 1 := hp 1
  have h₂ : 0 < r 2 := hp 2
  have h₃ : 0 < r 3 := hp 3
  have hx : 0 < 1 - r 0 := by linarith
  have hy : 0 < 1 - r 0 - r 1 := by linarith
  exact mul_nonneg (by positivity) (mean_nonneg _ _ _)

theorem high_flat_positive :
    ENNReal.ofReal high =
    ∫⁻ r, ENNReal.ofReal (raw (r 0) (r 1) (r 2)) ∂flat 3 1 := by
  rw [high_positive, flat_eq _ _ measurable_raw.ennreal_ofReal]
  simp only [simplex, pad, push]
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with x hx
  have hu := sub_pos.mpr hx.2
  let F := fun y r => ENNReal.ofReal (mean x y ((1-x-y)*r))
  have hm : Measurable (Function.uncurry F) :=
    (measurable_mean measurable_const measurable_fst
      ((measurable_const.sub measurable_fst).mul measurable_snd)).ennreal_ofReal
  have hG : Measurable (fun y => ∫⁻ r, F y r ∂seg 1) := hm.lintegral_prod_right
  rw [scale_positive hu hG, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr hu).ne')]
  apply lintegral_congr_ae
  filter_upwards [ae_interior (1-x)] with y hy
  have hv := sub_pos.mpr hy.2
  have hz : Measurable (fun z => ENNReal.ofReal (mean x y z)) :=
    (measurable_mean measurable_const measurable_const measurable_id).ennreal_ofReal
  unfold F
  rw [scale_positive hv hz, ← mul_assoc, ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hu hv),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [raw, one_div, ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hu hv)).le]

theorem high_flat :
    Integrable (fun r : Shape.Stream => raw (r 0) (r 1) (r 2)) (flat 3 1) ∧
    high = ∫ r, raw (r 0) (r 1) (r 2) ∂flat 3 1 := by
  have hn : 0 ≤ᵐ[flat 3 1] (fun r => raw (r 0) (r 1) (r 2)) :=
    (flat_inside 3 zero_lt_one).mono (fun _ hr => raw_nonneg hr)
  have hp : 0 ≤ high := integral_nonneg (fun _ => charge_pos _ _)
  constructor
  · exact ⟨measurable_raw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (by rw [← high_flat_positive]; exact ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hn measurable_raw.aestronglyMeasurable,
      ← high_flat_positive, ENNReal.toReal_ofReal hp]

end SpectralChen.Endpoint
