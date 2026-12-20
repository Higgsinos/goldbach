import Second.Early.VeryShortFinal

/-! The directed scalar prices for the full three-coordinate row use a
small additional allowance for the virtual-coordinate restoration. -/
namespace Second.Early
open Second.Flow Real
open SignedReflection.Targets

def checkActualRow02 (row : Row02) : Bool :=
  let cost := lossFee02 row+restoreFee02 row+tailBook02 row+row.reflection+100
  decide (10000*(2*cost+ordinaryBook02 row+squareBook02 row)+23*2*scale02<10000*2*scale02)

theorem actual_numeric02_core (D A Q R T F : ℕ)
    (h' : 10000*(2*(D+R+T+F+100)+A+Q)+23*2*scale02<10000*2*scale02) :
    (D:ℝ)/scale02+((A:ℝ)+Q)/(2*scale02)+(R:ℝ)/scale02+(T:ℝ)/scale02+(F:ℝ)/scale02+
      0.00000001<1-0.00230 := by
  have hh : (10000:ℝ)*(2*((D:ℝ)+R+T+F+100)+A+Q)+23*2*(scale02:ℝ)<10000*2*(scale02:ℝ) := by exact_mod_cast h'
  have hp := div_lt_div_of_pos_right hh (show 0<(10000:ℝ)*2*scale02 by norm_num [scale02])
  have heq : ((10000:ℝ)*(2*((D:ℝ)+R+T+F+100)+A+Q)+23*2*(scale02:ℝ))/(10000*2*scale02)=
      (D:ℝ)/scale02+((A:ℝ)+Q)/(2*scale02)+(R:ℝ)/scale02+(T:ℝ)/scale02+(F:ℝ)/scale02+0.00000001+0.00230 := by
    norm_num [scale02]
    ring
  rw [heq,div_self (by norm_num [scale02] : (10000:ℝ)*2*scale02≠0)] at hp
  linarith only [hp]

theorem actual_numeric02 {row : Row02} (h : checkActualRow02 row=true) :
    (lossFee02 row:ℝ)/scale02+((ordinaryBook02 row:ℝ)+squareBook02 row)/(2*scale02)+
      (restoreFee02 row:ℝ)/scale02+(tailBook02 row:ℝ)/scale02+(row.reflection:ℝ)/scale02+0.00000001<1-0.00230 :=
  actual_numeric02_core _ _ _ _ _ _ (of_decide_eq_true h)

theorem very_short_range_of_checked (G : GRH) (hcheck : ∀ row∈rows02,checkActualRow02 row=true)
    (href : ∀ (N : ℕ) (row : Row02) (hr : row∈rows02) (hN : 0<N) (he : Even N)
      (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16),
      (actualCell02 N row hr hN hu).F₃ ≤ (row.reflection:ℝ)/scale02)
    {N : ℕ} (hN : 0<N) (he : Even N) (hl : 14 ≤ log N) (hu : log N<21) :
    0<SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  obtain ⟨row,hr,hl',hu'⟩ := coverage02 hl hu
  exact very_short_cell_positive G hr hN he hl' hu' (href N row hr hN he hl' hu') (actual_numeric02 (hcheck row hr))

end Second.Early

