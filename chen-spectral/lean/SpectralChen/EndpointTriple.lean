import SpectralChen.CubatureDual
import SpectralChen.CubatureWitness

/-!
# A kernel-checked lower bound for the entire third column

The grid has 210 positively oriented and 190 negatively oriented cells.
The score check includes every cell, without symmetry multipliers.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Grid Cubature.Rule

def cell (k : Tile 20) :=
  Sum.elim (fun j => up k.1.val j.val) (fun j => down k.1.val j.val) k.2

def witness (g h : ℕ → ℕ → Q) (k : Tile 20) :=
  Sum.elim (fun j => g k.1.val j.val) (fun j => h k.1.val j.val) k.2

def tileScore (g h : ℕ → ℕ → Q) (k : Tile 20) := score (cell k) (witness g h k)

theorem valid_cell (k : Tile 20) : (cell k).valid := by
  rcases k with ⟨i,j|j⟩
  · exact up_valid (i := i.val) i.isLt (j := j.val) (by omega)
  · exact down_valid (i := i.val) i.isLt (j := j.val) (by omega)

theorem cell_parts (k : Tile 20) {r : Shape.Stream} (hr : Barycentric (coord 2 r)) :
    listing 3 (transform k r) = parts (cell k) (coord 2 r) := by
  have he : r 0 + r 1 + r 2 = 1 := bary_sum hr
  rcases k with ⟨i,j|j⟩
  · simp [listing,transform,Grid.lengths,scaled,placement,plus,pad,Shape.push,parts,
      X,Y,Z,coord,cell,up]
    linarith only [he]
  · simp [listing,transform,Grid.lengths,scaled,placement,minus,pad,Shape.push,parts,
      X,Y,Z,coord,cell,down]
    constructor
    · ring
    constructor
    · ring
    · linarith only [he]

theorem row_eq (n : ℕ) (f : ℕ → ℤ) : row n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,List.range_succ,List.map_append,List.sum_append,Fin.sum_univ_castSucc]
    simpa [row] using congrArg (· + f n) ih

theorem total_eq (g h : ℕ → ℕ → Q) : total g h = ∑ k : Tile 20, tileScore g h k := by
  rw [total,row_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [show 20-i.val = 20-i.val-1+1 by omega, show 19-i.val = 20-i.val-1 by omega,row_eq,row_eq]
  rfl

def budget (g h : ℕ → ℕ → Q) (k : Tile 20) :=
  max ((tileScore g h k : ℝ) / base / denom) 0

theorem local_lower (g h : ℕ → ℕ → Q) (k : Tile 20) :
    ENNReal.ofReal (budget g h k) ≤
      ∫⁻ r, columnDensity (listing 3 (transform k r)) ∂uniform 2 := by
  rw [budget,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)]
  refine (score_le (valid_cell k) (witness g h k)).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [coord_barycentric 2] with r hr
  rw [cell_parts k hr]

theorem grid_lower (g h : ℕ → ℕ → Q) :
    area 20 * ((total g h : ℝ) / base / denom) / 6 ≤ massV 2 := by
  have hb := column_mesh (cover (by decide : 0 < 20)) measurable_transform
    (fun _ => area_nonneg _) (fun _ => le_max_right _ _) (local_lower g h)
  rw [show (Nat.factorial (2+1):ℝ) = 6 by norm_num [Nat.factorial]] at hb
  refine le_trans ?_ hb
  rw [total_eq,Int.cast_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (le_max_left _ _) (area_nonneg _)

end SpectralChen.Endpoint.Dual

namespace SpectralChen.Endpoint
open Cubature Cubature.Grid Cubature.Rule SpectralChen.Endpoint.Dual

theorem massV_three : 0.252419224 ≤ massV 2 := by
  refine le_trans ?_ (grid_lower positive negative)
  rw [check_total]
  norm_num [denom,area,Endpoint.Dual.scale,base,Wave.c]

end SpectralChen.Endpoint
