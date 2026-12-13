import SpectralChen.IsometryVariance
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Extension from polynomial data

Only pointwise continuity of each scalar observation on the profile space is
required. The proof constructs the limit in the observation space, then identifies
it almost everywhere by passing to a subsequence. There is no assumption that the
measure of the set of observations is finite.
-/

noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

abbrev Profile (z : ℝ) := Lp ℝ 2 (seg z)

theorem polynomial_mem (z : ℝ) (p : ℝ[X]) : MemLp (fun x => p.eval x) 2 (seg z) :=
  (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
    ((p.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- The L² class of a polynomial on the residual interval. -/
def poly (z : ℝ) (p : ℝ[X]) : Profile z := (polynomial_mem z p).toLp _

theorem poly_sub (z : ℝ) (p q : ℝ[X]) : poly z (p-q) = poly z p - poly z q := by
  unfold poly
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => eval_sub p q t)

theorem dense_poly (z : ℝ) : DenseRange (poly z) := by
  intro f
  apply (BoundedContinuousFunction.toLp_denseRange ℝ (seg z) (p := 2) ℝ
    (by norm_num)).induction_on (p := fun g => g ∈ closure (range (poly z))) f isClosed_closure
  intro g
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  let v := Lp.const 2 (seg z) (1 : ℝ)
  let δ := ε / (‖v‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 z g g.continuous.continuousOn δ hd
  use p
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := δ) (g := v) ?_) ?_
  · filter_upwards [Lp.coeFn_sub (poly z p) (BoundedContinuousFunction.toLp 2 (seg z) ℝ g),
      (polynomial_mem z p).coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 (seg z) ℝ g,
      Lp.coeFn_const 2 (seg z) (1 : ℝ), ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 h4 h5
    unfold poly v at *
    rw [h1, Pi.sub_apply, h2, h3, h4, Function.const_apply, norm_one, mul_one, Real.norm_eq_abs]
    exact (hp t (Ioc_subset_Icc_self h5)).le
  · calc
      _ < δ * (‖v‖+1) := by linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem inner_integral {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ w, f w * g w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hw hw'
  rw [hw, hw', Real.inner_apply]

theorem sq_integral {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ w, f w ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_integral]
  simp only [pow_two]

variable {z : ℝ}

/-- Dense extension for a family of continuous linear observations. -/
theorem extend_norm (T : Ω → Profile z →L[ℝ] ℝ)
    (hmem : ∀ p, MemLp (fun w => T w (poly z p)) 2 μ)
    (heq : ∀ p, (∫ w, (T w (poly z p)) ^ 2 ∂μ) = ∫ t, p.eval t ^ 2 ∂seg z)
    (f : Profile z) :
    ∃ h : MemLp (fun w => T w f) 2 μ, ‖h.toLp _‖ = ‖f‖ := by
  let Q := fun p => (hmem p).toLp _
  have normQ (p : ℝ[X]) : ‖Q p‖ = ‖poly z p‖ := by
    have e : ‖Q p‖ ^ 2 = ‖poly z p‖ ^ 2 :=
      (sq_integral (hmem p)).trans ((heq p).trans (sq_integral (polynomial_mem z p)).symm)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have subQ (p q : ℝ[X]) : Q (p-q) = Q p - Q q := by
    unfold Q
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun w => by simp [poly_sub])
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (dense_poly z f)
  choose p hp using hu
  have ht' : Tendsto (fun n => poly z (p n)) atTop (𝓝 f) := by simp_rw [hp]; exact ht
  have hq : CauchySeq (fun n => Q (p n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht'.cauchySeq ε hε
    use N
    intro i hi j hj
    simpa only [dist_eq_norm, ← subQ, normQ, poly_sub] using hN i hi j hj
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hq
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have he : ⇑g =ᵐ[μ] fun w => T w f := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => (hmem (p (s n))).coeFn_toLp)]
      with w hw hew
    apply tendsto_nhds_unique hw
    exact (((T w).continuous.tendsto f).comp (ht'.comp hs.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => (hew n).symm)
  have hm := (Lp.memLp g).ae_eq he
  refine ⟨hm, ?_⟩
  have e : hm.toLp _ = g := Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [e]
  exact tendsto_nhds_unique hg.norm
    (ht'.norm.congr' (Eventually.of_forall fun n => (normQ (p n)).symm))

/-- The complete mixed Gram identity by polarization. -/
theorem extend_inner (T : Ω → Profile z →L[ℝ] ℝ)
    (hmem : ∀ p, MemLp (fun w => T w (poly z p)) 2 μ)
    (heq : ∀ p, (∫ w, (T w (poly z p)) ^ 2 ∂μ) = ∫ t, p.eval t ^ 2 ∂seg z)
    (f g : Profile z) :
    (∫ w, T w f * T w g ∂μ) = ⟪f,g⟫ := by
  obtain ⟨hf,ef⟩ := extend_norm T hmem heq f
  obtain ⟨hg,eg⟩ := extend_norm T hmem heq g
  obtain ⟨hs,es⟩ := extend_norm T hmem heq (f-g)
  have e : hs.toLp _ = hf.toLp _ - hg.toLp _ := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun w => map_sub (T w) f g)
  rw [e] at es
  have h := congrArg (fun x : ℝ => x ^ 2) es
  rw [norm_sub_sq_real, norm_sub_sq_real, ef, eg, inner_integral] at h
  linarith only [h]

end SpectralChen.Shape
