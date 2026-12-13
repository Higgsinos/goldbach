import SpectralChen.SamplingBound
import SpectralChen.ShapeBoxAssembly
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the actual masses in every compact layer

The terminal coordinate integrates out, leaving precisely the ordered
shape measure in the isometry. No simultaneous limit in the number of
marked factors and the integer scale is taken.
-/

noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Shape ShapeBox
open scoped Topology Classical

theorem extra_layers : ExtraLayerLaw := by
  intro F hf j n hj
  have hl := path_limit hf hj
  obtain ⟨B,hB⟩ := observations_bounded hf j n hj
  have hm (N : ℕ) : AEStronglyMeasurable (observation F j n N) (cube (n+1)) :=
    (readout_integrable n N 1 _).1.aestronglyMeasurable
  have hi : Integrable (fun _ => B) (cube (n+1)) := integrable_const _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,?_⟩
  · filter_upwards [hl] with r hr
    exact le_of_tendsto hr.norm (hB.mono (fun _ hb => hb r))
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) (Eventually.of_forall hm)
    (hB.mono (fun _ hb => Eventually.of_forall hb)) hi hl
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact exact_mean n hN one_pos _

theorem layers : LayerLaw := layers_of_extra extra_layers

end SpectralChen.Sampling
