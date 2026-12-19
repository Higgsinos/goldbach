import Chen.Estimates.Early.ReciprocalMicroPack

/-! A one-sided interval error is paid only on positive increments of the
reversed kernel. The unpaid balance is the largest suffix discrepancy. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset
set_option maxHeartbeats 2000000
variable {B x n i j k a b t : ℕ}

def upcost (f : ℕ → ℕ) (n : ℕ) := vec 1 (fun i => f (i+1)-f i) n
lemma upcost_mono (f : ℕ → ℕ) : Monotone (upcost f) := by
  intro a b h
  simp only [upcost,vec_one]
  exact sum_le_sum_of_subset (range_mono h)

def balance (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max 0 (balance d n + d n)
variable {d : ℕ → ℝ} {e : ℝ} {J : ℕ}

lemma balance_suffix (d : ℕ → ℝ) (n : ℕ) :
    0 ≤ balance d n ∧ ∃ i ≤ n, balance d n = ∑ j ∈ Ico i n, d j := by
  induction n with
  | zero => exact ⟨le_rfl,0,le_rfl,by simp [balance]⟩
  | succ n ih =>
    obtain ⟨_,i,hi,he⟩ := ih
    rw [balance]
    refine ⟨le_max_left _ _,?_⟩
    rcases le_total (balance d n + d n) 0 with h|h
    · exact ⟨n+1,le_rfl,by rw [max_eq_left h]; simp⟩
    · exact ⟨i,by omega,by rw [max_eq_right h,he,sum_Ico_succ_top hi]⟩

lemma variation_bound (f : ℕ → ℕ) (fz : f 0 = 0)
    (he : 0 ≤ e) (hd : ∀ a b, a ≤ b → b ≤ n →
      (∑ i ∈ Ico a b, d i) ≤ if b ≤ J then (0:ℝ) else e) (hk : k ≤ n) :
    (∑ i ∈ range n, d i * f (k-i)) ≤ e * upcost f (k-J) := by
  have hb : ∀ i ≤ n, 0 ≤ balance d i ∧ balance d i ≤ if i ≤ J then (0:ℝ) else e := by
    intro i hi
    obtain ⟨hp,j,hj,he⟩ := balance_suffix d i
    exact ⟨hp,he.trans_le (hd j i hj hi)⟩
  suffices aux : ∀ m ≤ n,
      (∑ i ∈ range m, d i * f (k-i)) ≤ balance d m * f (k-m) +
        e * ((upcost f (k-J):ℝ) - upcost f (k-max J m)) by
    have h := aux n le_rfl
    rw [Nat.sub_eq_zero_of_le hk,fz,Nat.sub_eq_zero_of_le (show k ≤ max J n by omega)] at h
    simpa [upcost,vec] using h
  intro m hm
  induction m with
  | zero => simp [balance]
  | succ m ih =>
    have hu := (hb _ hm).2
    have hl := (hb _ hm).1
    have hd' : balance d m + d m ≤ balance d (m+1) := le_max_right _ _
    have hstep := mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ f (k-m) by positivity)
    rw [sum_range_succ]
    apply (add_le_add_left (ih (by omega : m ≤ n)) _).trans
    by_cases hm' : m < J
    · rw [max_eq_left (by omega : m+1 ≤ J),max_eq_left hm'.le]
      rw [if_pos (by omega : m+1 ≤ J)] at hu
      rw [le_antisymm hu hl] at hstep ⊢
      linarith
    rw [if_neg (by omega : ¬m+1 ≤ J)] at hu
    rw [max_eq_right (by omega : J ≤ m+1),max_eq_right (by omega : J ≤ m)]
    by_cases hk' : k ≤ m
    · rw [Nat.sub_eq_zero_of_le hk'] at hstep ⊢
      rw [Nat.sub_eq_zero_of_le (by omega : k ≤ m+1)]
      linarith
    let i := k-(m+1)
    have hi : k-m=i+1 := by unfold i;omega
    rw [hi] at hstep ⊢
    have hr : upcost f (i+1) = upcost f i + (f (i+1)-f i) := by simp [upcost,vec]
    rw [hr,Nat.cast_add]
    have hs : (f (i+1):ℝ) - f i ≤ ↑(f (i+1) - f i : ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : f (i+1) ≤ f (i+1) - f i + f i)
    have hinc := (mul_le_mul_of_nonneg_left hs hl).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
    change _ ≤ balance d (m+1) * (f i:ℝ) + e * ((upcost f (k-J):ℝ)-upcost f i)
    linarith

end SignedReflection.Reciprocal.Micro
