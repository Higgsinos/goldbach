import GaussianLinnik.Gaussian
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fourier orthogonality on the product of two unit circles, with
the Gaussian pairing `Re(α z)`. -/

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace GaussianLinnik

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

abbrev torusHaar : Measure Torus :=
  (AddCircle.haarAddCircle (T := (1 : ℝ))).prod AddCircle.haarAddCircle

def character (z : GaussianInt) (α : Torus) : ℂ :=
  fourier z.re α.1 * fourier (-z.im) α.2

theorem character_zero (α : Torus) : character 0 α = 1 := by
  simp [character]

theorem character_add (p q : GaussianInt) (α : Torus) :
    character (p + q) α = character p α * character q α := by
  change fourier (p.re + q.re) α.1 * fourier (-(p.im + q.im)) α.2 = _
  rw [neg_add, fourier_add, fourier_add]
  unfold character
  ring

theorem character_neg (p : GaussianInt) (α : Torus) :
    character (-p) α = conj (character p α) := by
  change fourier (-p.re) α.1 * fourier (-(-p.im)) α.2 = _
  rw [fourier_neg, fourier_neg]
  exact (map_mul (starRingEnd ℂ) _ _).symm

theorem continuous_character (p : GaussianInt) : Continuous (character p) :=
  ((fourier p.re).continuous.comp continuous_fst).mul
    ((fourier (-p.im)).continuous.comp continuous_snd)

theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) (α : Torus) :
    character (∑ i ∈ s, f i) α = ∏ i ∈ s, character (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, character_add, ih]

private theorem integral_fourier_one_circle (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), fourier n x ∂AddCircle.haarAddCircle) =
      if n = 0 then (1 : ℂ) else 0 := by
  classical
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simpa [fourierCoeff, ← fourier_apply, fourier_zero, Pi.single_apply, eq_comm] using h

theorem integral_character (z : GaussianInt) :
    (∫ α, character z α ∂torusHaar) = if z = 0 then (1 : ℂ) else 0 := by
  classical
  unfold character
  rw [integral_prod_mul, integral_fourier_one_circle, integral_fourier_one_circle]
  by_cases h : z = 0
  · subst z
    simp
  · have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h (Zsqrtd.ext hn.1 hn.2)
    rcases hne with hre | him
    · simp [h, hre]
    · simp [h, him]

/-- Integrate a weighted finite sum of characters, keeping precisely the
tuples with the desired Gaussian sum. -/
theorem integral_weighted_character {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (total : ι → GaussianInt) (z : GaussianInt) :
    (∫ α, ∑ j ∈ s, (a j : ℂ) * character (total j - z) α ∂torusHaar) =
      ∑ j ∈ s, (if total j = z then (a j : ℂ) else 0) := by
  classical
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, integral_character]
    by_cases h : total j = z <;> simp [sub_eq_zero, h]
  · intro j _
    exact ((continuous_character (total j - z)).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- On a finite sample of primes we can use any radial or other weights.
The archimedean prime sum in the paper is this sum at its chosen scale. -/
def primeSum (primes : Finset GaussianInt) (a : GaussianInt → ℝ) (α : Torus) : ℂ :=
  ∑ p ∈ primes, (a p : ℂ) * character p α

def powerAverage (b L : ℕ) (α : Torus) : ℂ :=
  ∑ j : Fin L, ((L : ℂ)⁻¹ * character (varpi ^ (b + 1 + j.val)) α)

private theorem powerAverage_pow (b L k : ℕ) (α : Torus) :
    powerAverage b L α ^ k =
      ∑ e : Fin k → Fin L, ((L : ℂ)⁻¹)^k *
        character (∑ i, varpi ^ (b + 1 + (e i).val)) α := by
  classical
  calc
    _ = ∏ _i : Fin k, powerAverage b L α := by simp
    _ = ∑ e : Fin k → Fin L, ∏ i, ((L : ℂ)⁻¹ *
          character (varpi ^ (b + 1 + (e i).val)) α) := by
      unfold powerAverage
      exact Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_mul_distrib, ← character_sum]
      simp

private theorem primeSum_conj (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (α : Torus) :
    conj (primeSum primes a α) = ∑ q ∈ primes, (a q : ℂ) * character (-q) α := by
  simp only [primeSum, map_sum, map_mul, Complex.conj_ofReal, character_neg]

/-- The finite weighted coefficient of `S ⋅ conj(S) ⋅ w^k` on the actual
Gaussian torus (prior to imposing the prime estimates). -/
def fourierCount (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (b L : ℕ) (z : GaussianInt) (k : ℕ) : ℝ :=
  (∫ α, primeSum primes a α * conj (primeSum primes a α) *
      powerAverage b L α ^ k * character (-z) α ∂torusHaar).re

theorem fourierCount_eq (primes : Finset GaussianInt) (a : GaussianInt → ℝ)
    (b L : ℕ) (z : GaussianInt) (k : ℕ) :
    fourierCount primes a b L z k =
      ∑ p ∈ primes, ∑ q ∈ primes, ∑ e : Fin k → Fin L,
        if p + (-q) + (∑ i, varpi ^ (b + 1 + (e i).val)) = z
        then a p * a q * (((L : ℝ)⁻¹)^k) else 0 := by
  classical
  unfold fourierCount
  have h (α : Torus) :
      primeSum primes a α * conj (primeSum primes a α) * powerAverage b L α ^ k *
          character (-z) α =
      ∑ pqe ∈ primes ×ˢ (primes ×ˢ (Finset.univ : Finset (Fin k → Fin L))),
        ((a pqe.1 * a pqe.2.1 * (L : ℝ)⁻¹ ^ k : ℝ) : ℂ) *
          character ((pqe.1 + (-pqe.2.1) + ∑ i, varpi ^ (b + 1 + (pqe.2.2 i).val)) - z) α := by
    rw [primeSum_conj, powerAverage_pow]
    unfold primeSum
    simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    let term (p q : GaussianInt) (e : Fin k → Fin L) :=
      ((a p : ℂ) * character p α) * ((a q : ℂ) * character (-q) α) *
        ((L : ℂ)⁻¹ ^ k * character (∑ i, varpi ^ (b + 1 + (e i).val)) α) *
        character (-z) α
    have hreorder : (∑ e, ∑ q ∈ primes, ∑ p ∈ primes, term p q e) =
        ∑ p ∈ primes, ∑ q ∈ primes, ∑ e, term p q e := calc
      _ = ∑ e, ∑ p ∈ primes, ∑ q ∈ primes, term p q e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ primes, ∑ e, ∑ q ∈ primes, term p q e := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    change (∑ e, ∑ q ∈ primes, ∑ p ∈ primes, term p q e) = _
    rw [hreorder]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro e _
    simp only [term, sub_eq_add_neg, character_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  simp_rw [h]
  rw [integral_weighted_character]
  simp only [Finset.sum_product, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> rfl

theorem fourierCount_nonneg {primes : Finset GaussianInt} {a : GaussianInt → ℝ}
    (ha : ∀ p ∈ primes, 0 ≤ a p) (b L : ℕ) (z : GaussianInt) (k : ℕ) :
    0 ≤ fourierCount primes a b L z k := by
  classical
  rw [fourierCount_eq]
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> positivity [ha p hp, ha q hq]

theorem representsExactly_of_fourierCount_pos
    {primes : Finset GaussianInt} {a : GaussianInt → ℝ} {b L k : ℕ} {z : GaussianInt}
    (hp : ∀ p ∈ primes, Prime p) (h : 0 < fourierCount primes a b L z k) :
    RepresentsExactly z k := by
  classical
  rw [fourierCount_eq] at h
  obtain ⟨p, hpmem, hpw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨q, hqmem, hqw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpw
  obtain ⟨e, _, hew⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqw
  split_ifs at hew with he
  · exact ⟨p, -q, (fun i => b + 1 + (e i).val), hp p hpmem, (hp q hqmem).neg,
      (fun i => show 0 < b + 1 + (e i).val by omega), he.symm⟩
  · contradiction

end
end GaussianLinnik
