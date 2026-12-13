import SpectralChen.AbsoluteClip
import SpectralChen.EndpointPair
import SpectralChen.Regularity

/-! # Row and column tests at the unshifted endpoints -/

noncomputable section
namespace SpectralChen.Absolute
open Wave

def Phi (s A B D : ℝ) : ℝ :=
  let g := min (firstMass s A B) (D^2/2)
  g - g^2/D^2

def Phi₀ (l : List ℝ) := Phi limitRatio (A l) (Endpoint.B₀ l) (D l)

def J₀ (l : List ℝ) := Q (U l) (Endpoint.V₀ l) - R (U l) (Endpoint.V₀ l)

end SpectralChen.Absolute
