import SpectralChen.MellinWeighted
import SpectralChen.MellinMeasurable

/-! # The two-, four-, and forced-frequency limits for arbitrary admissible transforms -/
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {n r : ι → ℕ}
  {f g u v : ℝ → ℂ} {m k : ℂ}

lemma weighted_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    {M : ι → Plane → ℂ} (hm : ∀ i, StronglyMeasurable (M i))
    (hb : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in l, ∀ s t : ℝ, ∃ z : ℂ,
      M i (s,t) = LZ (n i) s t * z ∧ ‖z‖ ≤ D * (height s t)^(1/8:ℝ))
    {a : Plane → ℂ} (hl : ∀ p, Tendsto (fun i => M i p) l (𝓝 (a p))) :
    Tendsto (fun i => twice (fun p => weight f g p * M i p)) l
      (𝓝 (twice (fun p => weight f g p * a p))) := by
  obtain ⟨C,_,hc⟩ := weighted_zeta hf hg
  obtain ⟨D,hd,hb'⟩ := hb
  apply twice_dct
  · exact fun i => (weight_measurable hf hg).mul (hm i).aestronglyMeasurable
  · refine ⟨D*C,?_⟩
    filter_upwards [h.eventually hc,hb'] with i hi hi'
    rintro ⟨s,t⟩
    obtain ⟨z,hz,hz'⟩ := hi' s t
    rw [hz,← mul_assoc,norm_mul]
    apply (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans
    rw [mul_left_comm,mul_assoc D C]
    exact mul_le_mul_of_nonneg_left (hi s t) hd
  · exact fun p => (hl p).const_mul _

lemma pull_two (c : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) := by
  rw [← show twice (fun p => weight f g p * F p) =
    contour (fun s => contour (fun t => f s * g t * F (s,t))) from rfl,← twice_mul]
  exact congrArg twice (funext fun _ => mul_left_comm _ _ _)

theorem I₀_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m) (h : Tendsto n l atTop) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₀ f g (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₀ (n i)) (fun _ => measurable_M₀ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1)] with i hi hn
      intro s t
      refine ⟨_,?_,(hi s t).2.2⟩
      rw [M₀,K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t),LZ]
      ring) (fun p => K₀_limit h p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_two (f := f) (g := g) (Real.log (n i)) (fun p => K₀ (n i) (shift (n i) p.1) (shift (n i) p.2)))

lemma pull_div (c d : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p/d)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) / d := by
  rw [mul_div_right_comm,← pull_two (f := f) (g := g) _ F]
  apply congrArg twice
  funext p
  ring

theorem I₁_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₁ f g (n i)/singularSeries (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₁ (n i)) (fun _ => measurable_M₁ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,(hi s t).2.1⟩
      rw [M₁,K₁_eq (by omega) he' (shift_pos hn s) (shift_pos hn t),LZ,
        ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => K₁_limit h he p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i)) (fun p => K₁ (n i) (shift (n i) p.1) (shift (n i) p.2)))

theorem IStar_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    (hr : Tendsto r l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (r i) ∧ (r i).Coprime (n i)) :
    Tendsto (fun i => (Real.log (n i):ℂ) * IStar f g (n i) (r i)/singularSeries (n i))
      l (𝓝 0) := by
  have hh := weighted_limit hf hg h (M := fun i => MStar (n i) (r i))
    (fun _ => measurable_MStar _ _) (a := fun _ => 0) (by
      refine ⟨_,mul_nonneg residueCost_pos.le (Real.sqrt_nonneg smallPrimeConstant),?_⟩
      filter_upwards [h.eventually forced_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,hi he'.1 _ he'.2.1 he'.2.2 s t⟩
      rw [MStar,KStar,(forced_product (by omega) he'.1 he'.2.1.ne_zero he'.2.2
        (shift_pos hn s) (shift_pos hn t)).tprod_eq,LZ,← mul_assoc _ _ (singularSeries _ : ℂ),
        mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => KStar_limit h hr he p.1 p.2)
  rw [show twice (fun p => weight f g p * 0) = 0 by simp [twice,contour]] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i))
    (fun p => KStar (n i) (r i) (shift (n i) p.1) (shift (n i) p.2)))

end SpectralChen.Mellin
