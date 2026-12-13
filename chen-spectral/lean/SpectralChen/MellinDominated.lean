import SpectralChen.MellinDecay

/-! # Dominated convergence for two and four nested contours -/

noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory Real
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Four := Plane × Plane
abbrev planar : Measure Plane := volume.prod volume
abbrev fourfold : Measure Four := planar.prod planar

def twice (f : Plane → ℂ) := contour (fun s => contour (fun t => f (s,t)))
def four (f : Four → ℂ) := twice (fun p => twice (fun q => f (p,q)))
def scale₂ := (2*(π:ℂ))*(2*(π:ℂ))

lemma twice_eq {f : Plane → ℂ} (hf : Integrable f planar) :
    twice f = (∫ p, f p ∂planar) / scale₂ := by
  rw [twice,contour,integral_prod f hf,scale₂]
  simp only [contour,integral_div,div_div]

lemma four_eq {f : Four → ℂ} (hf : Integrable f fourfold) :
    four f = (∫ p, f p ∂fourfold) / (scale₂*scale₂) := by
  have he : (fun p => twice (fun q => f (p,q))) =ᵐ[planar]
      fun p => (∫ q, f (p,q) ∂planar)/scale₂ := by
    filter_upwards [hf.prod_right_ae] with p hp
    exact twice_eq hp
  have hi := (hf.integral_prod_left.div_const scale₂).congr he.symm
  rw [four,twice_eq hi,integral_congr_ae he,integral_div,integral_prod f hf,div_div]

variable {ι α : Type*} [MeasurableSpace α] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem normalized_dct {μ : Measure α} {F : ι → α → ℂ} {f : α → ℂ}
    {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (he : ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ bound p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p)))
    (A : (α → ℂ) → ℂ) (d : ℂ)
    (hA : ∀ g, Integrable g μ → A g = (∫ p, g p ∂μ)/d) :
    Tendsto (fun i => A (F i)) l (𝓝 (A f)) := by
  have he' : ∀ᶠ i in l, ∀ᵐ p ∂μ, ‖F i p‖ ≤ bound p :=
    he.mono (fun _ h => .of_forall h)
  have hl' : ∀ᵐ p ∂μ, Tendsto (fun i => F i p) l (𝓝 (f p)) := .of_forall hl
  have ht := tendsto_integral_filter_of_dominated_convergence bound (.of_forall hm) he' hb hl'
  have hm' : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae l hm hl'
  have hf : Integrable f μ := hb.mono' hm' (.of_forall fun p =>
    le_of_tendsto (hl p).norm (he.mono fun _ hi => hi p))
  rw [hA f hf]
  apply (ht.div_const d).congr'
  filter_upwards [he'] with i he
  exact (hA _ (hb.mono' (hm i) he)).symm

theorem twice_dct {F : ι → Plane → ℂ} {f : Plane → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) planar)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * envelope p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => twice (F i)) l (𝓝 (twice f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct (envelope_integrable.const_mul C) hm hC hl twice scale₂
    (fun _ => twice_eq)

theorem four_dct {F : ι → Four → ℂ} {f : Four → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) fourfold)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * (envelope p.1 * envelope p.2))
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => four (F i)) l (𝓝 (four f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct ((envelope_integrable.mul_prod envelope_integrable).const_mul C)
    hm hC hl four (scale₂*scale₂) (fun _ => four_eq)

lemma twice_mul (c : ℂ) (f : Plane → ℂ) : twice (fun p => c*f p) = c*twice f := by
  simp_rw [twice,contour_mul c]

lemma four_mul (c : ℂ) (f : Four → ℂ) : four (fun p => c*f p) = c*four f := by
  simp_rw [four,twice_mul c]

lemma four_split (f g : Plane → ℂ) :
    four (fun p => f p.1*g p.2) = twice f * twice g := by
  rw [four]
  simp_rw [twice_mul]
  rw [mul_comm,← twice_mul]
  congr 1
  funext p
  exact mul_comm _ _

end SpectralChen.Mellin
