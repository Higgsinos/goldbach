import SpectralChen.BoxData

/-!
# Finite partial summation in a spectral seminorm

The same inequality applies to a single character and to the total
variation over the whole conductor range. We never choose a different
endpoint on the individual summands of an averaged estimate.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve

theorem abel_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : E → ℝ) (hp : P 0 = 0) (hadd : ∀ x y, P (x+y) ≤ P x+P y)
    (hsmul : ∀ (r : ℝ) (x : E), P (r • x) = |r| * P x)
    {m n : ℕ} (hmn : m ≤ n) (f : ℕ → E) (w v : ℕ → ℝ)
    {C A : ℝ} (hc : 0 ≤ C) (hA : |w n| ≤ A) (hv : v n ≤ A)
    (hv₀ : 0 ≤ v m) (hd : ∀ i, m ≤ i → i < n → |w i - w (i+1)| ≤ v (i+1) - v i)
    (h : ∀ i, m ≤ i → i ≤ n → P (∑ j ∈ Ioc m i, f j) ≤ C) :
    P (∑ j ∈ Ioc m n, w j • f j) ≤ 2*A*C := by
  let S (i : ℕ) := ∑ j ∈ Ioc m i, f j
  let T (i : ℕ) := ∑ j ∈ Ioc m i, w j • f j
  have main : ∀ i, m ≤ i → i ≤ n → P (T i - w i • S i) ≤ v i*C := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      simpa [S,T,hp] using (mul_nonneg hv₀ hc)
    | succ i hi ih =>
      intro hit
      have he : T (i+1) - w (i+1) • S (i+1) =
          T i - w i • S i + (w i - w (i+1)) • S i := by
        unfold T S
        rw [sum_Ioc_succ_top hi, sum_Ioc_succ_top hi,smul_add,sub_smul]
        abel
      have hx := hd i hi hit
      rw [he]
      refine (hadd _ _).trans ?_
      rw [hsmul]
      refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (h i hi (by omega)) (abs_nonneg _))).trans ?_
      linarith [mul_le_mul_of_nonneg_right hx hc]
  change P (T n) ≤ _
  rw [← sub_add_cancel (T n) (w n • S n)]
  refine (hadd _ _).trans ?_
  rw [hsmul]
  exact (add_le_add ((main n hmn le_rfl).trans (mul_le_mul_of_nonneg_right hv hc))
    ((mul_le_mul_of_nonneg_left (h n hmn le_rfl) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hA hc))).trans_eq (by ring)

theorem cost_zero (T : Finset ℕ+) (h : ℕ) : blockCost T h 0 = 0 := by simp [blockCost]

theorem cost_smul (T : Finset ℕ+) (h : ℕ) (c : ℝ) (G : Spectrum) :
    blockCost T h (c • G) = |c| * blockCost T h G := by
  simp only [blockCost, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_sum, ← mul_div_assoc]

end SpectralChen.Boxes