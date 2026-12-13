import SpectralChen.AbsoluteMeshScore
import SpectralChen.EndpointTriple

/-! Common triangular coordinates and integration for both clipped tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Absolute.Mesh
open Shape Endpoint Cubature Cubature.Rule Endpoint.Dual

def Valid (c : Cell) :=
  (c.s = 1 ∧ 0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z ∨
    c.s = -1 ∧ 1 ≤ c.x ∧ 1 ≤ c.y ∧ 1 ≤ c.z) ∧ c.x+c.y+c.z+c.s = 60

theorem up_valid {i j : ℕ} (hi : i < 60) (hj : j < 60-i) : Valid (up60 i j) := by
  simp only [Valid,up60]
  exact ⟨Or.inl ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

theorem down_valid {i j : ℕ} (hi : i < 60) (hj : j < 59-i) : Valid (down60 i j) := by
  simp only [Valid,down60]
  exact ⟨Or.inr ⟨trivial,by omega,by omega,by omega⟩,by ring⟩


def pieces (c : Cell) (l : Corner → ℝ) := [X c l/60, Y c l/60, Z c l/60]

theorem coord_total (c : Cell) (hc : Valid c) {l : Corner → ℝ} (hl : Barycentric l) :
    X c l + Y c l + Z c l = 60 := by
  have he : (c.x:ℝ) + c.y + c.z + c.s = 60 := by exact_mod_cast hc.2
  unfold X Y Z
  linarith only [he,congrArg (fun t => (c.s:ℝ)*t) (bary_sum hl)]

theorem coord_positive {c : Cell} (hc : Valid c) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < X c l ∧ 0 < Y c l ∧ 0 < Z c l := by
  unfold X Y Z
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1),
      add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [bary_sum hl,hp 1,hp 2], by linarith [bary_sum hl,hp 0,hp 2],
      by linarith [bary_sum hl,hp 0,hp 1]⟩


open Cubature.Grid

def cell (k : Tile 60) :=
  Sum.elim (fun j => up60 k.1.val j.val) (fun j => down60 k.1.val j.val) k.2

theorem valid_cell (k : Tile 60) : Valid (cell k) := by
  rcases k with ⟨i,j|j⟩
  · exact up_valid (i := i.val) i.isLt (j := j.val) (by omega)
  · exact down_valid (i := i.val) i.isLt (j := j.val) (by omega)

theorem cell_pieces (k : Tile 60) {r : Shape.Stream} (hr : Barycentric (coord 2 r)) :
    listing 3 (transform k r) = pieces (cell k) (coord 2 r) := by
  have he : r 0 + r 1 + r 2 = 1 := bary_sum hr
  rcases k with ⟨i,j|j⟩
  · simp [listing,transform,Grid.lengths,scaled,placement,plus,pad,Shape.push,pieces,
      X,Y,Z,coord,cell,up60]
    linarith only [he]
  · simp [listing,transform,Grid.lengths,scaled,placement,minus,pad,Shape.push,pieces,
      X,Y,Z,coord,cell,down60]
    constructor
    · ring
    constructor
    · ring
    · linarith only [he]


theorem sum_eq (f : Cell → ℤ) : sum60 f = ∑ k : Tile 60, f (cell k) := by
  rw [sum60,Endpoint.Dual.row_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [line,show 60-i.val = 60-i.val-1+1 by omega, show 59-i.val = 60-i.val-1 by omega,Endpoint.Dual.row_eq,Endpoint.Dual.row_eq]
  rfl

def rho (F : List ℝ → ℝ) := weighted (fun l => ENNReal.ofReal (F l))

theorem mesh {F : List ℝ → ℝ} (hm : regularReal F) (hs : symmetricReal F)
    (hn : ∀ l, 0 ≤ F l) (hi : Integrable (liftShape 1 F) law)
    {f : Cell → ℤ} {B : ℝ} (_hb : 0 < B)
    (hl : ∀ c : Cell, Valid c → ENNReal.ofReal ((f c : ℝ) / B) ≤
      ∫⁻ r, rho F (pieces c (coord 2 r)) ∂uniform 2) :
    (sum60 f : ℝ) / B / 43200 ≤ simplexMass 2 F := by
  let b := fun k : Tile 60 => max ((f (cell k) : ℝ) / B) 0
  have hnon (k : Tile 60) : 0 ≤ area 60 * b k := mul_nonneg (area_nonneg _) (le_max_right _ _)
  have hr : Regular (rho F) :=
    regular_weighted (fun {_} _ {_} h => (hm h).ennreal_ofReal)
  have hx : ENNReal.ofReal (∑ k, area 60 * b k) ≤ simplex 2 1 (rho F) := by
    rw [(cover (by decide : 0 < 60)).expand measurable_transform hr,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hnon k)]
    apply Finset.sum_le_sum
    intro k _
    rw [ENNReal.ofReal_mul (area_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ bot_le
    unfold b
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,
      max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)]
    refine (hl _ (valid_cell k)).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [coord_barycentric 2] with r h
    rw [cell_pieces k h]
  have he := ENNReal.toReal_mono (finite_layer 2 hm hs hn hi).ne
    (ENNReal.div_le_div_right hx ((2+1).factorial : ℝ≥0∞))
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun k _ => hnon k)),
    ENNReal.toReal_natCast,show (Nat.factorial (2+1):ℝ) = 6 by norm_num [Nat.factorial]] at he
  refine le_trans ?_ he
  rw [sum_eq,Int.cast_sum,Finset.sum_div,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  apply le_trans (b := area 60 * ((f (cell k):ℝ) / B) / 6)
  · unfold area; norm_num; exact le_of_eq (by ring)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (area_nonneg _)) (by norm_num)

end SpectralChen.Absolute.Mesh

