import SpectralChen.ShapeBoxLayers
import SpectralChen.ShapeBoxExtra

/-!
# From fixed-factor laws to all compact progression estimates
-/

noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter MeasureTheory
open scoped Classical Topology

theorem square_lift (F : Form) :
    (fun w => wave F w ^ 2) = liftShape 1 (fun l => F l ^ 2) := by
  ext w
  rw [wave,div_pow,Real.sq_sqrt (residual_nonneg zero_lt_one w),div_eq_inv_mul,liftShape]

theorem cost_form : paid = rowShape := by
  funext l
  simp only [paid,linear,rowShape]
  split
  · rw [← gain_eq,charge,penalty,gain,root]
    ring
  ring

theorem square_mass (h : LayerLaw) {F : Form} (hf : Stable F) (hi : MemLp (wave F) 2 law)
    (j : ℕ) :
    Tendsto (Matrix.mass (sample j (fun l => F l ^ 2))) evenInfinity
      (𝓝 (sectionMean j (fun w => wave F w ^ 2))) := by
  have hp := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  rw [square_lift] at hp ⊢
  rw [section_eq _ _ hp]
  exact h.limit hf.square j

theorem LayerLaw.masses (h : LayerLaw) : Masses := by
  constructor
  · exact square_mass h stable_B mem_B
  · exact square_mass h stable_V mem_V
  · intro j
    have hi := rowCost_integrable
    rw [Shape.rowCost_eq,← cost_form] at hi
    change Tendsto (Matrix.mass (costTest j)) evenInfinity (𝓝 (sectionMean j rowCost))
    rw [Shape.rowCost_eq,← cost_form,section_eq _ _ hi,← sample_paid]
    exact h.limit stable_paid j
  · intro j
    have hi := longCost_integrable
    rw [longCost_eq] at hi
    change Tendsto (Matrix.mass (highTest j)) evenInfinity (𝓝 (sectionMean j longCost))
    rw [longCost_eq,section_eq _ _ hi,← sample_high]
    exact h.limit stable_high j
  · intro j
    rw [← sample_linear]
    exact ⟨_,h.limit stable_linear j⟩

theorem LayerLaw.primes (h : LayerLaw) (hu : Boxes.Uniform) :
    Distribution Matrix.primes 1 :=
  prime_distribution hu (prime_layer h)

theorem LayerLaw.progressions (h : LayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  ShapeBox.progressions hu (h.primes hu) h.masses

theorem ExtraLayerLaw.progressions (h : ExtraLayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  (layers_of_extra h).progressions hu

end SpectralChen.Sampling
