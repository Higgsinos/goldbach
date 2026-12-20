import Second.Early.Safe02Actual
import Second.Early.Cell
import Second.Early.GeometryTable
import SpectralChen.Reflection.GlobalOrderedEarlyStage

/-! Exact endpoint and prime-base geometry of the three-coordinate
cells. The exponential lower and upper comparisons are independent
finite arithmetic facts. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower log_bound)
open SpectralChen.Resolvent.Finite.Early (exp_upper)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def yGrid02 : Array ℕ := #[75,76,76,77,77,77,78,78,78,79,79,79,80,80,80,81,81,81,82,82,82,83,83,83,84,84,84,85,85,85,86,86,86,87,87,87,88,88,88,89,89,89,90,90,90,91,91,91,92,92,92,93,93,93,94,94,94,95,95,95,96,96,96,97,97,97,98,98,98,99,99,99,100,100,100,101,101,101,102,102,102,103,103,103,104,104,104,105,105,105,106,106,106,107,107,107,108,108,108,109,109,109,110,110,110,111,111,111,112,112,112,113]

def cellY02 (row : Row02) : ℝ := (yGrid02[row.left-224]?.getD 0:ℝ)/16

def geometry02 (row : Row02) : Prop :=
  let j := yGrid02[row.left-224]?.getD 0
  224 ≤ row.left ∧ row.left<336 ∧ 11 ≤ row.y ∧ row.y ≤ row.root ∧ row.y ≤ 1500 ∧
    75 ≤ j ∧ j ≤ 113 ∧ row.left+1 ≤ 3*j ∧
    row.y*prec ≤ lower (2*j) 32 ∧ prec<(row.y+1)*SpectralChen.Resolvent.Finite.Early.Row.expLo (2*j) ∧
    prec<(row.endRoot+1)*SpectralChen.Resolvent.Finite.Early.Row.expLo (row.left+1)

instance (row : Row02) : Decidable (geometry02 row) := by unfold geometry02; infer_instance

theorem geometry02_checked {row : Row02} (hr : row ∈ rows02) : geometry02 row := by
  have h : rows02.all (fun r => decide (geometry02 r))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) row hr)

theorem y02_exp {row : Row02} (hr : row ∈ rows02) :
    (row.y:ℝ) ≤ exp (cellY02 row) ∧ exp (cellY02 row) < (row.y:ℝ)+1 := by
  let j := yGrid02[row.left-224]?.getD 0
  obtain ⟨_,_,hy,_,_,_,hj,_,hlo,hhi,_⟩ := geometry02_checked hr
  have hpos : 0<row.y := by omega
  have hh := log_bound hpos (by decide : 0<32) hlo
  have h' := exp_upper (i:=2*j) (j:=row.y) (by omega) hhi
  have he : cellY02 row=((2*j:ℕ):ℝ)/32 := by unfold cellY02 j; push_cast; ring
  rw [he]
  exact ⟨(log_le_iff_le_exp (by exact_mod_cast hpos)).mp hh,h'⟩

theorem upper02_sqrt {N : ℕ} {row : Row02} (hr : row ∈ rows02) (hN : 0<N)
    (hu : log N < ((row.left+1:ℕ):ℝ)/16) : Nat.sqrt N ≤ row.endRoot := by
  have h := geometry02_checked hr
  have hend := exp_upper (i:=row.left+1) (j:=row.endRoot) (by have hh := h.2.1; omega) h.2.2.2.2.2.2.2.2.2.2
  have hsqrt : (Nat.sqrt N:ℝ) ≤ exp (log N/2) := by
    have hsq : ((Nat.sqrt N:ℝ))^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have heq : (exp (log N/2))^2=N := by rw [pow_two,←exp_add,add_halves,exp_log hn]
    nlinarith only [hsq,heq,exp_pos (log N/2),sq_nonneg ((Nat.sqrt N:ℝ)-exp (log N/2)),Nat.cast_nonneg (α:=ℝ) N.sqrt]
  have hlt := hsqrt.trans_lt ((exp_lt_exp.mpr (by linarith : log N/2 < ((row.left+1:ℕ):ℝ)/32)).trans hend)
  have hcast : Nat.sqrt N<row.endRoot+1 := by exact_mod_cast hlt
  omega

theorem parameters02 {N : ℕ} {row : Row02} (hr : row ∈ rows02)
    (hu : log N < ((row.left+1:ℕ):ℝ)/16) :
    0 ≤ Z02 ∧ Z02 ≤ cellY02 row ∧ 14 ≤ ((row.left+1:ℕ):ℝ)/16 ∧
      ((row.left+1:ℕ):ℝ)/16 ≤ Z02+3*cellY02 row ∧ ((row.left+1:ℕ):ℝ)/16 ≤ 19*Z02 := by
  obtain ⟨hl,hh,_,_,_,hj,_,hcut,_,_,_⟩ := geometry02_checked hr
  let j := yGrid02[row.left-224]?.getD 0
  have hY : (75:ℝ)/16 ≤ cellY02 row := by
    have h' : (75:ℝ) ≤ j := by exact_mod_cast hj
    change (75:ℝ)/16 ≤ (j:ℝ)/16
    linarith
  have hz : (3:ℝ)/2 ≤ Z02 := by
    unfold Z02
    have h := SpectralChen.Intervals.Rows.Quadratic.Mark.log_lower (by norm_num : (0:ℝ)<7) 89
    norm_num at h ⊢
    linarith
  have hz' : Z02 ≤ 2 := by
    unfold Z02
    have h := log_bound (x:=7) (a:=2) (b:=1) (by decide) (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  have hl' : (224:ℝ) ≤ row.left := by exact_mod_cast hl
  have hh' : (row.left:ℝ)<336 := by exact_mod_cast hh
  have hcut' : ((row.left+1:ℕ):ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast hcut
  have hy : cellY02 row=(j:ℝ)/16 := rfl
  push_cast at hcut'
  push_cast
  rw [hy]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def actualCell02 (N : ℕ) (row : Row02) (hr : row ∈ rows02) (hN : 0<N)
    (hu : log N < ((row.left+1:ℕ):ℝ)/16) : Cell N :=
  let hp := parameters02 hr hu
  shortCell N Z02 (cellY02 row) (((row.left+1:ℕ):ℝ)/16) hN hp.2.2.1 hp.1 hp.2.1 hu.le hp.2.2.2.1 hp.2.2.2.2

end Second.Early
