import SpectralChen.Reflection.GlobalOrderedWindow

/-! Fixed logarithmic parameters on the half-line. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell

def infinite (L : ℝ) (hl : 4600 ≤ L) : Cell :=
  ⟨0.089 * L,L/3,L,1,by norm_num,by linarith,by linarith⟩

theorem infinite_Q (L : ℝ) (hl : 4600 ≤ L) :
    (infinite L hl).Q = ⌊Real.exp (L/3)⌋₊ := by
  simp only [Q,infinite,show L-2*(L/3)=L/3 by ring]

theorem infinite_z (L : ℝ) (hl : 4600 ≤ L) : 2 ≤ (infinite L hl).z :=
  le_trans (by linarith [Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1)
    (Real.exp_le_exp.mpr (by simp only [infinite]; linarith))

end SpectralChen.Intervals.Rows.Ordered.Cell
