import SpectralChen.Transfer.GlobalResolventData

/-!
# An exact upper quadrature for the three prices on the half-line

Only 64 intervals in the logarithm of the marking prime are required.
At the right endpoint the scale is rounded down to a multiple of 1/32.
The logarithm of the endpoint ratio is bounded by its tangent.
The T2 allowance in each interval can be as large as 10⁻¹².
-/
noncomputable section
namespace SpectralChen.Resolvent.Prices
open Finset

def num (j : ℕ) : ℕ := 17088 + 733*j

def edge (j : ℕ) : ℝ := (num j : ℝ) / 192000

theorem edge_left : edge 0 = 0.089 := by norm_num [edge,num]
theorem edge_right : edge 64 = 1/3 := by norm_num [edge,num]

theorem edge_pos (j : ℕ) : 0 < edge j := by unfold edge num; positivity

theorem edge_mono : StrictMono edge := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast (show num i < num j by unfold num; omega))
    (by norm_num)

def root (u : ℝ) : ℝ := (0.496-u)/(1.005*0.089)
def reflected : ℝ := 0.485/(0.19*1.005)

def idx (j : ℕ) : ℕ := 3200*(95232-num (j+1))/1717344

def cost (j : ℕ) : ℕ :=
  (200000000000 + 201*points false (idx j)) *
    (733000000000000+num j) / (400000000000000*num j) + 1

def test (j : ℕ) : Bool := decide
    (32 ≤ idx j ∧ idx j ≤ 180 ∧
      1717344*idx j + 3200*num (j+1) ≤ 3200*95232 ∧
      (200000000000+201*points false (idx j)) * (733000000000000+num j)
        ≤ cost j * (400000000000000*num j))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem certificate :
    (List.range 64).all test = true ∧
    ((List.range 64).map cost).sum = 797726086 := by decide +kernel

theorem sum_cost : ∑ j ∈ range 64, (cost j:ℝ)/1000000000 = 0.797726086 := by
  have e (k : ℕ) : ∑ j ∈ range k, cost j = ((List.range k).map cost).sum := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, List.range_succ]; simp
  rw [← sum_div, ← Nat.cast_sum, e, certificate.2]
  norm_num

theorem test_result (j : ℕ) (hj : j < 64) :
    32 ≤ idx j ∧ idx j ≤ 180 ∧ x (idx j) ≤ root (edge (j+1)) ∧
    (1+1.005*((points false (idx j):ℝ)/1000000000)) *
        (733/(num j:ℝ) + 1/1000000000000) / 2 ≤ (cost j:ℝ)/1000000000 := by
  have h := List.all_eq_true.mp certificate.1 j (List.mem_range.mpr hj)
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨ha,hb,?_,?_⟩
  · have hi : 1717344*(idx j:ℝ)+3200*num (j+1) ≤ 3200*95232 := by exact_mod_cast hc
    unfold root edge x
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hi]
  · have hi : (200000000000+201*(points false (idx j):ℝ)) *
        (733000000000000+num j) ≤ (cost j:ℝ) * (400000000000000*num j) := by
      exact_mod_cast hd
    have hn : (0:ℝ) < num j := by unfold num; positivity
    field_simp
    linarith only [hi]

theorem log_ratio (j : ℕ) :
    Real.log (edge (j+1) / edge j) ≤ 733 / (num j:ℝ) := by
  apply (Real.log_le_sub_one_of_pos (div_pos (edge_pos _) (edge_pos _))).trans
  have hn : (0:ℝ) < num j := by unfold num; positivity
  have hn' : (num (j+1):ℝ) = num j + 733 := by unfold num; push_cast; ring
  unfold edge
  rw [hn']
  field_simp
  linarith

variable {F : Bool → ℝ → ℝ}

theorem unmarked_bound (h : Readings F) :
    1.005 * F true (root 0) ≤ 0.000615613 := by
  have hp : points true 177 = 612550 := by decide +kernel
  have h' := h.at_grid (b:=true) (i:=177) (s:=root 0) (by decide)
    (by decide) (by norm_num [x,root])
  rw [hp] at h'
  norm_num at h'
  linarith only [h']

theorem reflected_bound (h : Readings F) :
    0.134 * (1 + 1.005 * F false reflected) ≤ 0.192448 := by
  have hp : points false 81 = 434008401 := by decide +kernel
  have h' := h.at_grid (b:=false) (i:=81) (s:=reflected) (by decide)
    (by decide) (by norm_num [x,reflected])
  rw [hp] at h'
  norm_num at h'
  linarith only [h']

theorem marked_bin (h : Readings F) {j : ℕ} (hj : j < 64) {w : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ Real.log (edge (j+1) / edge j) + 1/1000000000000) :
    (1+1.005*F false (root (edge (j+1)))) * w / 2 ≤ (cost j:ℝ)/1000000000 := by
  obtain ⟨ha,hb,hc,hd⟩ := test_result j hj
  have hq := h.at_grid (b:=false) ha hb hc
  apply le_trans _ hd
  refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ hw (by positivity)) (by norm_num)
  · linarith only [hq]
  · exact hw'.trans (add_le_add_left (log_ratio j) _)

theorem marked_bound (h : Readings F) (w : ℕ → ℝ)
    (hw : ∀ j < 64, 0 ≤ w j)
    (hw' : ∀ j < 64, w j ≤ Real.log (edge (j+1) / edge j) + 1/1000000000000) :
    ∑ j ∈ range 64, (1+1.005*F false (root (edge (j+1)))) * w j / 2 ≤ 0.797726086 := by
  rw [← sum_cost]
  exact sum_le_sum fun j hj =>
    marked_bin h (mem_range.mp hj) (hw j (mem_range.mp hj)) (hw' j (mem_range.mp hj))

#print axioms marked_bound
#print axioms unmarked_bound
#print axioms reflected_bound
end SpectralChen.Resolvent.Prices
