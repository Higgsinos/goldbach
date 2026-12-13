import SpectralChen.CubatureCubic
import SpectralChen.CubatureUpperWitness
import SpectralChen.EndpointColumn

/-!
# Third-layer upper bound and the remaining high-layer budget
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Upper
open Cubature Cubature.Grid

def cell (k : Tile 10) :=
  Sum.elim (fun j => up k.1.val j.val) (fun j => down k.1.val j.val) k.2

def witness (k : Tile 10) :=
  Sum.elim (fun j => positive k.1.val j.val) (fun j => negative k.1.val j.val) k.2

theorem cell_test (k : Tile 10) : test (cell k) (witness k) := by
  rcases k with ⟨i,j|j⟩
  · exact positive_checked i ⟨j.val,by omega⟩
  · exact negative_checked i ⟨j.val,by omega⟩

theorem valid_cell (k : Tile 10) : (cell k).valid := by
  rcases k with ⟨i,j|j⟩
  · change (up i.val j.val).valid
    simp only [Cell.valid,up]
    exact ⟨Or.inl ⟨trivial,by omega,by omega,by omega⟩,by ring⟩
  · change (down i.val j.val).valid
    simp only [Cell.valid,down]
    exact ⟨Or.inr ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

theorem cell_parts (k : Tile 10) {r : Shape.Stream} (hr : Barycentric (coord 2 r)) :
    listing 3 (transform k r) = (cell k).parts (coord 2 r) := by
  have he : r 0 + r 1 + r 2 = 1 := Dual.bary_sum hr
  obtain ⟨hx,hy,hz⟩ := linear_coords (cell k) hr
  rw [Cell.parts,hx,hy,hz]
  rcases k with ⟨i,j|j⟩
  · simp [listing,transform,Grid.lengths,scaled,placement,plus,pad,Shape.push,coord,cell,up]
    linarith only [he]
  · simp [listing,transform,Grid.lengths,scaled,placement,minus,pad,Shape.push,coord,cell,down]
    constructor
    · ring
    constructor
    · ring
    · linarith only [he]

theorem sum_eq : total = ∑ k : Tile 10, (witness k).score := by
  rw [total,show row = Dual.row from rfl,Dual.row_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [show 10-i.val = 10-i.val-1+1 by omega,show 9-i.val = 10-i.val-1 by omega,
    Dual.row_eq,Dual.row_eq]
  rfl

theorem row_upper :
    third ≤ area 10 * ((total:ℝ) / 60 / 10000000) / 6 := by
  have hu (k : Tile 10) := local_upper (valid_cell k) (cell_test k)
  rw [sum_eq,Int.cast_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply third_mesh (cover (by decide : 0 < 10)) measurable_transform
    (fun _ => area_nonneg _) (fun k => (hu k).1)
  intro k
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hu k).2
  filter_upwards [coord_barycentric 2] with r hr
  rw [cell_parts k hr]

end SpectralChen.Endpoint.Upper

namespace SpectralChen.Endpoint

theorem third_sharp : third < 0.084426385 := by
  refine lt_of_le_of_lt Upper.row_upper ?_
  rw [Upper.total_eq]
  norm_num [Cubature.Grid.area]

theorem table_of_high (h : high ≤ 0.04311362) : Table :=
  table_of_rows (third_sharp.le.trans (by norm_num)) h

theorem row_of_high (h : high ≤ 0.043183615) : rowIntegral < 0.12762 := by
  rw [rowIntegral,Shape.row_shape_integral]
  apply row_displacement
  rw [split_row]
  linarith only [h,third_sharp]

theorem ordinary_of_high (ha : CompactMoments shapeSections Shape.K)
    (h : high ≤ 0.043183615) : EventuallyChen :=
  ordinary_of_compact ha (row_of_high h).le column_bound.le

end SpectralChen.Endpoint
