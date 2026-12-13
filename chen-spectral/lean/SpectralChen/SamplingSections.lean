import SpectralChen.SamplingPool
import SpectralChen.ShapeBoxProfiles

/-! # The fixed-length form of the compact transfer -/

noncomputable section
namespace SpectralChen.Sampling
open Filter Shape ShapeBox MeasureTheory
open scoped Classical Topology

def layerMean (F : Form) (j n N : ℕ) :=
  normFactor N 1 * ∑ m ∈ pool n N 1, sample j F N m

def layerFunction (F : Form) (j n : ℕ) (r : Stream) :=
  if (n,r) ∈ compactSet j then liftShape 1 F (n,r) else 0

def LayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube n) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube n))

/-- At the last step an additional uniform coordinate selects the final prime.
The limiting lengths depend only on the earlier marks. -/
def ExtraLayerLaw : Prop :=
  ∀ (F : Form), Stable F → ∀ j n : ℕ, n ≤ j →
    Integrable (layerFunction F j n) (cube (n+1)) ∧
    Tendsto (layerMean F j n) atTop (𝓝 (∫ r, layerFunction F j n r ∂cube (n+1)))

end SpectralChen.Sampling
