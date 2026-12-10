import Linnik.Checkpoints
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Integer cell cover and mixed-endpoint bounds for the finite slabs -/

namespace Linnik

open Checkpoints
open scoped NNReal

def cellCount (family : Family) (slab : ℕ) : ℕ :=
  match family with
  | .direct12 => if slab ≤ 77 then 4 else if slab < 90 then 2 else 1
  | _ => if slab = 75 then 1 else if slab ≤ 90 then 4 else 2

theorem cellCount_pos (family : Family) (slab : ℕ) : 0 < cellCount family slab := by
  cases family with
  | secondMoment18 | direct17 =>
    by_cases h : slab = 75
    · simp [cellCount, h]
    · by_cases hw : slab ≤ 90 <;> simp [cellCount, h, hw]
  | direct12 =>
    by_cases h : slab ≤ 77
    · simp [cellCount, h]
    · by_cases hw : slab < 90 <;> simp [cellCount, h, hw]

def cellMillionths (family : Family) (row : Row) (index : ℕ) : ℕ :=
  (finiteCells family row.slab).getD index 0

/-- The numerical table has exactly the grid's number of cells in each row,
and the maximum computed for the row dominates every recorded cell. -/
theorem cell_table_checks (family : Family) (row : Row) (hr : row ∈ finiteRows family) :
    (finiteCells family row.slab).length = cellCount family row.slab ∧
    ∀ value ∈ finiteCells family row.slab, value ≤ row.budgetMillionths := by
  have lengths : (finiteRows family).all
      (fun r => decide ((finiteCells family r.slab).length = cellCount family r.slab)) = true := by
    cases family <;> decide
  have maxima : (finiteRows family).all (fun r => (finiteCells family r.slab).all
      (fun value => decide (value ≤ r.budgetMillionths))) = true := by
    cases family <;> decide
  exact ⟨of_decide_eq_true (List.all_eq_true.mp lengths row hr),
    fun value hv => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp maxima row hr) value hv)⟩

theorem cell_millionths_le (family : Family) {row : Row}
    (hr : row ∈ finiteRows family) {j : ℕ} (hj : j < cellCount family row.slab) :
    cellMillionths family row j ≤ row.budgetMillionths := by
  obtain ⟨hlen, hall⟩ := cell_table_checks family row hr
  have hi : j < (finiteCells family row.slab).length := hlen ▸ hj
  apply hall
  rw [cellMillionths, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

def cellCut (family : Family) (slab index : ℕ) : ℕ :=
  let count := cellCount family slab
  let divisor := count * scaleNumerator family
  ((count + index) * boundary family slab + (divisor - 1)) / divisor

/-- The grid in both verifiers, after intersecting with the first integer of the high range. -/
def cellLower (family : Family) (first slab index : ℕ) : ℕ :=
  max first (cellCut family slab index)

private theorem ceil_cut_le_iff {a d n : ℕ} (hd : 0 < d) :
    (a + (d - 1)) / d ≤ n ↔ a ≤ d * n := by
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

theorem cellCut_le_iff (family : Family) (slab index N : ℕ) :
    cellCut family slab index ≤ N ↔
      (cellCount family slab + index) * boundary family slab ≤
        (cellCount family slab * scaleNumerator family) * N := by
  apply ceil_cut_le_iff
  refine Nat.mul_pos (cellCount_pos _ _) ?_
  cases family <;> decide

/-- No integer between the first and last grid points can fall through a gap. -/
theorem cell_cover (family : Family) {first slab N : ℕ}
    (hfirst : first ≤ N)
    (hlo : boundary family slab ≤ scaleNumerator family * N)
    (hhi : scaleNumerator family * N < boundary family (slab + 1)) :
    ∃ j < cellCount family slab,
      cellLower family first slab j ≤ N ∧ N < cellLower family first slab (j + 1) := by
  let width := boundary family slab
  let count := cellCount family slab
  let x := scaleNumerator family * N
  have hw : 0 < width := Nat.mul_pos (Nat.two_pow_pos _) (by cases family <;> decide)
  have hc : 0 < count := cellCount_pos _ _
  have hx : x = width + (x - width) := (Nat.add_sub_of_le hlo).symm
  have hdouble : boundary family (slab + 1) = width + width := by
    simp only [boundary, width, pow_succ, Nat.mul_assoc]
    rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_two]
  have hd : x - width < width := by
    rw [hdouble] at hhi
    change x < width + width at hhi
    omega
  let j := count * (x - width) / width
  have hj : j < count := (Nat.div_lt_iff_lt_mul hw).2
    (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hd hc)
  have hleft : j * width ≤ count * (x - width) := Nat.div_mul_le_self _ _
  have hright : count * (x - width) < (j + 1) * width := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (count * (x - width)) hw
  have hxmul : count * x = count * width + count * (x - width) := by
    conv_lhs => rw [hx]
    rw [Nat.mul_add]
  refine ⟨j, hj, max_le hfirst ((cellCut_le_iff _ _ _ _).2 ?_), ?_⟩
  · change (count + j) * width ≤ (count * scaleNumerator family) * N
    rw [Nat.add_mul, Nat.mul_assoc]
    change count * width + j * width ≤ count * x
    rw [hxmul]
    omega
  · show N < max first (cellCut family slab (j + 1))
    apply lt_of_lt_of_le _ (le_max_right _ _)
    apply Nat.lt_of_not_ge
    intro h
    have hs := (cellCut_le_iff _ _ _ _).1 h
    change (count + (j + 1)) * width ≤ (count * scaleNumerator family) * N at hs
    rw [Nat.add_mul, Nat.mul_assoc] at hs
    change count * width + (j + 1) * width ≤ count * x at hs
    rw [hxmul] at hs
    omega

/-- At a fixed cell, all coefficients except the fixed charge and the
subtracted quadratic mass are nonnegative. The sieve profile uses
`ell * (pairMain + pairError / sqrt N) + pairSmall * ell^2 / N`. -/
structure CellProfile where
  fixed : ℝ
  h : ℝ≥0
  major2 : ℝ
  pairConstant : ℝ
  pairMain : ℝ≥0
  pairError : ℝ≥0
  pairSmall : ℝ≥0
  shift : ℝ≥0
  short : ℝ≥0

noncomputable def CellProfile.evaluate (p : CellProfile) (ell inverseRoot inverseN : ℝ) : ℝ :=
  p.fixed + (p.h : ℝ) * (p.pairConstant + ell * ((p.pairMain : ℝ) + (p.pairError : ℝ) * inverseRoot)
    + (p.pairSmall : ℝ) * ell ^ 2 * inverseN - p.major2)
    + (p.shift : ℝ) * inverseN ^ 2 + (p.short : ℝ) * ell ^ 2

noncomputable def CellProfile.atN (p : CellProfile) (N : ℝ) : ℝ :=
  p.evaluate (Real.log N) (1 / Real.sqrt N) (1 / N)

noncomputable def CellProfile.endpoints (p : CellProfile) (lo hi : ℝ) : ℝ :=
  p.evaluate (Real.log hi) (1 / Real.sqrt lo) (1 / lo)

theorem CellProfile.evaluate_le (p : CellProfile)
    {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) :
    p.evaluate a b c ≤ p.evaluate A B C := by
  have hA0 := ha.trans hA
  have hB0 := hb.trans hB
  have hC0 := hc.trans hC
  unfold evaluate
  gcongr

/-- The mixed endpoints, rather than monotonicity of the *total* budget,
justify enlarging a pointwise estimate to the entire cell. -/
theorem CellProfile.atN_le_endpoints (p : CellProfile) {lo N hi : ℝ}
    (hl : 1 ≤ lo) (hlo : lo ≤ N) (hhi : N ≤ hi) :
    p.atN N ≤ p.endpoints lo hi := by
  have lp : 0 < lo := by positivity
  have np : 0 < N := lp.trans_le hlo
  apply p.evaluate_le
  · exact Real.log_nonneg (hl.trans hlo)
  · positivity
  · positivity
  · exact (Real.log_le_log_iff np (np.trans_le hhi)).2 hhi
  · exact one_div_le_one_div_of_le (Real.sqrt_pos.2 lp) (Real.sqrt_le_sqrt hlo)
  · exact one_div_le_one_div_of_le lp hlo

/-- Markov's density bound uses the other endpoint for both factors. -/
theorem minor_density_le_endpoint {k N hi : ℝ} (hk : 0 ≤ k)
    (hN : 1 ≤ N) (hhi : N ≤ hi) :
    k * Real.sqrt N * Real.log N ^ 2 ≤ k * Real.sqrt hi * Real.log hi ^ 2 := by
  have np : 0 < N := by positivity
  have hlog := (Real.log_le_log_iff np (np.trans_le hhi)).2 hhi
  have hlog0 := Real.log_nonneg hN
  have hsqrt := Real.sqrt_le_sqrt hhi
  gcongr

end Linnik
