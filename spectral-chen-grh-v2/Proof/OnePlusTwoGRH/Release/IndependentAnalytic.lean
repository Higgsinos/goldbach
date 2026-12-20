import Mathlib

namespace OnePlusTwoGRH.Release.Independent

open scoped BigOperators

/-- The common interface is stated entirely in Mathlib's Dirichlet L-function language. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem zeta_half_plane (hGRH : DirichletGRH) (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1)

theorem schoenfeld_coefficient_le : (1 : ℝ) / (8 * Real.pi) ≤ 199 / 5000 := by
  apply (div_le_iff₀ (by positivity : 0 < (8 : ℝ) * Real.pi)).2
  linarith [Real.pi_gt_d4]

def primeInterval (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter Nat.Prime

private theorem psi_interval (a b : ℕ) (ordered : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) =
      ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
  have smaller : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := by
    intro n hn
    exact Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans ordered⟩
  have interval : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have split := Finset.sum_sdiff_eq_sub
    (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n) smaller
  rw [interval] at split
  simpa only [Chebyshev.psi, Nat.floor_natCast] using split.symm

theorem prime_count_mul_log_le_psi {lo hi : ℕ} (lower : 2 ≤ lo) (ordered : lo ≤ hi) :
    ((primeInterval lo hi).card : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ) ≤
      Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - Chebyshev.psi ((lo - 1 : ℕ) : ℝ) := by
  have lpos : 0 < ((lo - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < lo - 1 by omega)
  have inside : primeInterval lo hi ⊆ Finset.Ioc (lo - 1) (hi - 1) := by
    intro n hn
    obtain ⟨left, right⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  calc
    ((primeInterval lo hi).card : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)
        = ∑ n ∈ primeInterval lo hi, Real.log ((lo - 1 : ℕ) : ℝ) := by simp
    _ ≤ ∑ n ∈ primeInterval lo hi, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hspan, hprime⟩ := Finset.mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      apply Real.log_le_log lpos
      exact_mod_cast (show lo - 1 ≤ n from
        (Nat.sub_le _ _).trans (Finset.mem_Ico.mp hspan).1)
    _ ≤ ∑ n ∈ Finset.Ioc (lo - 1) (hi - 1), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg inside
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - Chebyshev.psi ((lo - 1 : ℕ) : ℝ) :=
      (psi_interval _ _ (Nat.sub_le_sub_right ordered 1)).symm

theorem prime_count_le_of_psi {lo hi : ℕ} {C : ℝ} (lower : 3 ≤ lo) (ordered : lo ≤ hi)
    (atLeft : |Chebyshev.psi ((lo - 1 : ℕ) : ℝ) - ((lo - 1 : ℕ) : ℝ)| ≤
      C * (Real.sqrt ((lo - 1 : ℕ) : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)^2))
    (atRight : |Chebyshev.psi ((hi - 1 : ℕ) : ℝ) - ((hi - 1 : ℕ) : ℝ)| ≤
      C * (Real.sqrt ((hi - 1 : ℕ) : ℝ) * Real.log ((hi - 1 : ℕ) : ℝ)^2)) :
    ((primeInterval lo hi).card : ℝ) ≤
      (((hi - 1 : ℕ) : ℝ) - ((lo - 1 : ℕ) : ℝ) +
        C * (Real.sqrt ((lo - 1 : ℕ) : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ)^2 +
             Real.sqrt ((hi - 1 : ℕ) : ℝ) * Real.log ((hi - 1 : ℕ) : ℝ)^2)) /
      Real.log ((lo - 1 : ℕ) : ℝ) := by
  have lpos : (1 : ℝ) < ((lo - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < lo - 1 by omega)
  apply (le_div_iff₀ (Real.log_pos lpos)).2
  apply (prime_count_mul_log_le_psi (by omega) ordered).trans
  rw [mul_add]
  linarith only [(abs_le.mp atLeft).1, (abs_le.mp atRight).2]

end OnePlusTwoGRH.Release.Independent
