import SpectralChen.CubatureTreeWitness
import SpectralChen.CubatureSound
import SpectralChen.EndpointRow

/-!
# Simultaneous numerical bounds on both shape integrals

The only remaining analytic hypothesis in the last theorem concerns
the arithmetic moments on compact sections.
-/

namespace SpectralChen.Endpoint
open Mesh

theorem high_certified (h : Chunk [] 75497472000 117334084754560073859072) :
    high < 0.04317072 := by
  apply lt_of_le_of_lt (certified h (by norm_num [massScale,D]))
  norm_num [costScale,massScale,D,Mesh.scale]

theorem high_sharp : high < 0.04317072 := high_certified Mesh.witness

theorem row_bound : rowIntegral < 0.12762 :=
  row_of_high (high_sharp.le.trans (by norm_num))

theorem ordinary (ha : CompactMoments shapeSections Shape.K) : EventuallyChen :=
  ordinary_of_high ha (high_sharp.le.trans (by norm_num))

end SpectralChen.Endpoint
