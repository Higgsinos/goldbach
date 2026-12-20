import Second.Flow.Approximation
import Mathlib.Data.Finset.Lattice.Fold

namespace Second.Flow

open scoped BigOperators
noncomputable section

lemma forwardDiff_add (f g : ℕ → ℝ) (n k : ℕ) :
    forwardDiff (fun j => f j+g j) n k = forwardDiff f n k+forwardDiff g n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [forwardDiff,ih]; ring

lemma forwardDiff_scale (f : ℕ → ℝ) (c : ℝ) (n k : ℕ) :
    forwardDiff (fun j => c*f j) n k = c*forwardDiff f n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [forwardDiff,ih]; ring

lemma forwardDiff_const_succ (c : ℝ) (n k : ℕ) :
    forwardDiff (fun _ => c) (n+1) k = 0 := by
  induction n generalizing k with
  | zero => simp [forwardDiff]
  | succ n ih => rw [forwardDiff, ih, ih, sub_zero]

/-- The discrete Leibniz identity when one factor is the independent variable. -/
lemma forwardDiff_mul_succ (f : ℕ → ℝ) (n k : ℕ) :
    forwardDiff (fun j => (j+1:ℝ)*f j) (n+1) k =
      ((k:ℝ)+(n:ℝ)+2)*forwardDiff f (n+1) k - ((n:ℝ)+1)*forwardDiff f n k := by
  induction n generalizing k with
  | zero => simp [forwardDiff]; push_cast; ring
  | succ n ih =>
    rw [forwardDiff,ih,ih]
    push_cast
    simp only [forwardDiff]
    ring

def invAmplitude (h : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ := f k/(h*(k+1))

lemma invAmplitude_mul (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) :
    (fun k : ℕ => h*((k+1:ℝ)*invAmplitude h f k)) = f := by
  funext k
  unfold invAmplitude
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp

lemma invAmplitude_zero (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) (k : ℕ) :
    ((k:ℝ)+1)*|forwardDiff (invAmplitude h f) 0 k| = |forwardDiff f 0 k|/h := by
  simp only [forwardDiff,invAmplitude,abs_div,abs_of_pos (show 0 < h*((k:ℝ)+1) by positivity)]
  field_simp

lemma invAmplitude_step (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) (n k : ℕ) :
    ((k:ℝ)+(n:ℝ)+2)*|forwardDiff (invAmplitude h f) (n+1) k| ≤
      |forwardDiff f (n+1) k|/h+((n:ℝ)+1)*|forwardDiff (invAmplitude h f) n k| := by
  have heq := forwardDiff_scale (fun j => (j+1:ℝ)*invAmplitude h f j) h (n+1) k
  rw [invAmplitude_mul h hh f,forwardDiff_mul_succ] at heq
  have he : ((k:ℝ)+(n:ℝ)+2)*forwardDiff (invAmplitude h f) (n+1) k =
      forwardDiff f (n+1) k/h+((n:ℝ)+1)*forwardDiff (invAmplitude h f) n k := by
    have he' : forwardDiff f (n+1) k/h =
        ((k:ℝ)+(n:ℝ)+2)*forwardDiff (invAmplitude h f) (n+1) k -
          ((n:ℝ)+1)*forwardDiff (invAmplitude h f) n k :=
      (div_eq_iff hh.ne').2 (by linarith only [heq])
    linarith only [he']
  rw [← abs_of_nonneg (show 0 ≤ (k:ℝ)+(n:ℝ)+2 by positivity),← abs_mul,he]
  calc
    _ ≤ |forwardDiff f (n+1) k/h|+|((n:ℝ)+1)*forwardDiff (invAmplitude h f) n k| := abs_add_le _ _
    _ = _ := by rw [abs_div,abs_of_pos hh,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- The point seminorm includes every derivative through order n. -/
def pointNorm (n k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.range (n+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |forwardDiff f j k|)

def tailNorm (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range n, |forwardDiff f j 0|

def harmonicSum (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1/((j:ℝ)+1)

lemma pointNorm_bound (n k : ℕ) (f : ℕ → ℝ) {A : ℝ}
    (h : ∀ j ≤ n, |forwardDiff f j k| ≤ A) : pointNorm n k f ≤ A := by
  apply Finset.sup'_le
  intro j hj
  exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma pointNorm_ge (n k j : ℕ) (f : ℕ → ℝ) (hj : j ≤ n) :
    |forwardDiff f j k| ≤ pointNorm n k f := by
  unfold pointNorm
  exact Finset.le_sup' (fun i => |forwardDiff f i k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma pointNorm_nonneg (n k : ℕ) (f : ℕ → ℝ) : 0 ≤ pointNorm n k f :=
  (abs_nonneg _).trans (pointNorm_ge n k 0 f (Nat.zero_le _))

lemma tailNorm_nonneg (n : ℕ) (f : ℕ → ℝ) : 0 ≤ tailNorm n f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma pointNorm_inv (n k : ℕ) (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) :
    pointNorm n k (invAmplitude h f) ≤ (1/h)*pointNorm n k f := by
  let M := pointNorm n k f/h
  have hM : 0 ≤ M := div_nonneg (pointNorm_nonneg n k f) hh.le
  have hbound : ∀ j ≤ n, |forwardDiff (invAmplitude h f) j k| ≤ M := by
    intro j
    induction j with
    | zero =>
      intro _
      have hc := invAmplitude_zero h hh f k
      have hd := div_le_div_of_nonneg_right (pointNorm_ge n k 0 f (Nat.zero_le _)) hh.le
      have hprod : |forwardDiff (invAmplitude h f) 0 k| ≤ ((k:ℝ)+1)*|forwardDiff (invAmplitude h f) 0 k| := by
        apply le_mul_of_one_le_left (abs_nonneg _)
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hprod.trans (hc ▸ hd)
    | succ j ih =>
      intro hj
      have hc := invAmplitude_step h hh f j k
      have hd := div_le_div_of_nonneg_right (pointNorm_ge n k (j+1) f hj) hh.le
      have he := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (show 0 ≤ (j:ℝ)+1 by positivity)
      have hsum : ((k:ℝ)+(j:ℝ)+2)*|forwardDiff (invAmplitude h f) (j+1) k| ≤ M+(j+1:ℝ)*M :=
        hc.trans (add_le_add hd he)
      have hprod : ((j:ℝ)+2)*|forwardDiff (invAmplitude h f) (j+1) k| ≤
          ((k:ℝ)+(j:ℝ)+2)*|forwardDiff (invAmplitude h f) (j+1) k| :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (abs_nonneg _)
      apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+2 by positivity)
      linarith only [hprod.trans hsum]
  have he := pointNorm_bound n k (invAmplitude h f) hbound
  convert he using 1
  unfold M
  ring

lemma tailNorm_inv_aux (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) (j : ℕ) :
    ((j:ℝ)+1)*|forwardDiff (invAmplitude h f) j 0| ≤ tailNorm (j+1) f/h := by
  induction j with
  | zero => simpa [tailNorm] using (invAmplitude_zero h hh f 0).le
  | succ j ih =>
    have he := invAmplitude_step h hh f j 0
    push_cast
    norm_num at he
    calc
      _ ≤ |forwardDiff f (j+1) 0|/h+((j:ℝ)+1)*|forwardDiff (invAmplitude h f) j 0| := by linarith only [he]
      _ ≤ |forwardDiff f (j+1) 0|/h+tailNorm (j+1) f/h := add_le_add le_rfl ih
      _ = _ := by
        have hsum : tailNorm ((j+1)+1) f = tailNorm (j+1) f+|forwardDiff f (j+1) 0| := by
          unfold tailNorm
          rw [Finset.sum_range_succ]
        rw [hsum]
        ring

lemma tailNorm_inv (n : ℕ) (h : ℝ) (hh : 0 < h) (f : ℕ → ℝ) :
    tailNorm n (invAmplitude h f) ≤ (harmonicSum n/h)*tailNorm n f := by
  unfold tailNorm harmonicSum
  calc
    _ ≤ ∑ j ∈ Finset.range n, (1/((j:ℝ)+1))*(tailNorm n f/h) := by
      apply Finset.sum_le_sum
      intro j hj
      have haux := tailNorm_inv_aux h hh f j
      have hm : tailNorm (j+1) f ≤ tailNorm n f := by
        unfold tailNorm
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_range.mp hj))
        exact fun _ _ _ => abs_nonneg _
      have hmain := haux.trans (div_le_div_of_nonneg_right hm hh.le)
      rw [one_div, ← div_eq_inv_mul]
      exact (le_div_iff₀ (show 0 < (j:ℝ)+1 by positivity)).2 (by linarith only [hmain])
    _ = _ := by rw [← Finset.sum_mul]; unfold tailNorm; ring

end
end Second.Flow
