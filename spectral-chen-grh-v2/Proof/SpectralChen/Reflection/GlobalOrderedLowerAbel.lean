import SpectralChen.Reflection.GlobalOrderedMarked
/-! Interval discrepancies are charged against the variation of the weight.
Only the positive part of the running excess is carried to the next bin. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shell
open Finset Real
variable {i j : ℕ} {E : ℝ}

def reserve (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if i ≤ k then max 0 (reserve a i k+a (k+1)) else 0

lemma start (a : ℕ → ℝ) (i : ℕ) : reserve a i i = 0 := by
  cases i <;> simp [reserve]

lemma piece (a : ℕ → ℝ) (hi : i ≤ j) :
    0 ≤ reserve a i j ∧ ∃ k, i ≤ k ∧ k ≤ j ∧ reserve a i j = ∑ l ∈ Ioc k j, a l := by
  induction j,hi using Nat.le_induction with
  | base => exact ⟨by rw [start],i,le_rfl,le_rfl,by simp [start]⟩
  | succ j hj ih =>
    obtain ⟨_,k,hk,hk',h⟩ := ih
    rw [reserve,ite_eq_left hj]
    refine ⟨le_max_left _ _,?_⟩
    rcases le_total (reserve a i j+a (j+1)) 0 with ht|ht
    · exact ⟨j+1,by omega,le_rfl,by simp [max_eq_left ht]⟩
    exact ⟨k,hk,by omega,by rw [max_eq_right ht,sum_Ioc_succ_top hk',h]⟩

theorem abel (a w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hi : i ≤ j)
    (hb : ∀ k l, i ≤ k → k ≤ l → l ≤ j → (∑ n ∈ Ioc k l, a n) ≤ E) :
    (∑ k ∈ Ioc i j, a k*w k) ≤
      E * (w j + ∑ k ∈ Ioc i j, max 0 (w (k-1)-w k)) := by
  have hu (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j) : reserve a i k ≤ E := by
    obtain ⟨_,l,hl,hl',h⟩ := piece a hk
    rw [h]
    exact hb _ _ hl hl' hk'
  have h (m : ℕ) (hm : i ≤ m) (hm' : m ≤ j) :
      (∑ k ∈ Ioc i m, a k*w k) ≤ reserve a i m*w m +
        E*(∑ k ∈ Ioc i m, max 0 (w (k-1)-w k)) := by
    induction m,hm using Nat.le_induction with
    | base => simp [start]
    | succ k hk ih =>
      have hk' : k ≤ j := by omega
      have ht' := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (w k-w (k+1))) (piece a hk).1
      have ht'' := mul_le_mul_of_nonneg_right (hu k hk hk') (le_max_left (0:ℝ) (w k-w (k+1)))
      rw [sum_Ioc_succ_top hk,sum_Ioc_succ_top hk,Nat.add_sub_cancel,
        reserve,ite_eq_left hk]
      linarith only [ih hk',ht',ht'',mul_le_mul_of_nonneg_right
        (le_max_right (0:ℝ) (reserve a i k+a (k+1))) (hw (k+1))]
  rw [mul_add]
  exact (h j hi le_rfl).trans (add_le_add_left (mul_le_mul_of_nonneg_right (hu j hi le_rfl)
    (hw j)) _)

end SpectralChen.Intervals.Rows.Ordered.Shell
