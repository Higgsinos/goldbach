import SpectralChen.AbsoluteMeshColumn
import SpectralChen.AbsoluteMeshRow
import SpectralChen.AbsoluteMeshColumnCheck
import SpectralChen.AbsoluteMeshRowCheck
import SpectralChen.AbsoluteRegular

/-! Kernel-checked bounds for the two clipped tests on the three-factor simplex. -/
noncomputable section
namespace SpectralChen.Absolute
open Shape Cubature.Rule Mesh

theorem triple_col_sharp : 0.21425886 ≤ simplexMass 2 J₀ := by
  refine le_trans ?_ (mesh regular_J₀ symmetric_J₀ J₀_nonneg J₀_integrable
    (by have := columnDen_pos; unfold base; positivity) column_local)
  rw [column_check]
  norm_num [base,columnDen,Wave.c]

theorem triple_row_sharp : 0.03611874 ≤ simplexMass 2 Phi₀ := by
  refine le_trans ?_ (mesh regular_Phi₀ symmetric_Phi₀ Phi₀_nonneg Phi₀_integrable
    (by norm_num) row_local)
  rw [row_check]
  norm_num

theorem triple_col : 0.21425 ≤ simplexMass 2 J₀ := by linarith only [triple_col_sharp]

theorem triple_row : 0.03608 ≤ simplexMass 2 Phi₀ := by linarith only [triple_row_sharp]

end SpectralChen.Absolute

