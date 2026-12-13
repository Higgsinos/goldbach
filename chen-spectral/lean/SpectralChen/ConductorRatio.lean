import SpectralChen.SingularSeries
import SpectralChen.Concrete
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The principal fraction of the spectral mass

Skipping the composite candidate four in the telescoping product is
enough for a uniform saving at every even modulus.
-/

noncomputable section
namespace SpectralChen

theorem initial_after_four (m : ℕ) :
    9/8 * (((m:ℝ)+2)+2)/(2*(((m:ℝ)+2)+1)) ≤ initialProduct (m+2) := by
  induction m with
  | zero =>
    norm_num [initialProduct,Finset.prod_range_succ,baseFactor,Nat.prime_three,show ¬ Nat.Prime 4 by decide]
  | succ m ih =>
    let x : ℝ := (m:ℝ) + 2
    have hx : 0 < x := by unfold x; positivity
    have ht : 0 ≤ 1-1/(x+2)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [show m.succ+2 = (m+2)+1 by omega, initialProduct_step, Nat.cast_succ]
    have hu := (baseFactor_bounds (m+2)).1
    push_cast at hu
    calc
      _ = (9/8 * (x+2)/(2*(x+1))) * (1-1/(x+2)^2) := by
        unfold x
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih hu ht (le_trans (by positivity) ih)

theorem primeProduct_strong : 9/16 ≤ primeProduct := by
  apply le_ciInf
  intro n
  refine le_trans ?_ (initialProduct_antitone (Nat.le_add_right n 2))
  refine le_trans ?_ (initial_after_four n)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem totient_real (N : ℕ) :
    (N.totient : ℝ) = N * ∏ p ∈ N.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at h
  exact h

lemma corrected_factor {p : ℕ} (hp : 2 < p) :
    (1:ℝ) ≤ (1 - (p:ℝ)⁻¹) * ((p:ℝ)-1) / ((p:ℝ)-2) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have ht : 0 < (p:ℝ)-2 := by linarith
  have ht' : 0 < (p:ℝ) := by linarith
  field_simp
  nlinarith

lemma totient_corrected {N : ℕ} (hN : N ≠ 0) (he : Even N) :
    (N:ℝ)/2 ≤ N.totient * localCorrection N := by
  have h2 : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he,hN⟩
  have hset : N.primeFactors.filter (fun p => 2 < p) = N.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_erase]
    by_cases h : p ∈ N.primeFactors
    · have := (Nat.prime_of_mem_primeFactors h).two_le
      exact ⟨fun hx => ⟨by omega,h⟩,fun hx => ⟨h,by omega⟩⟩
    · simp [h]
  have hprod : (1:ℝ) ≤
      (∏ p ∈ N.primeFactors.erase 2, (1 - (p:ℝ)⁻¹)) * localCorrection N := by
    rw [localCorrection, hset, ← Finset.prod_mul_distrib]
    apply Finset.one_le_prod₀
    intro p hp
    rw [← hset] at hp
    rw [← mul_div_assoc]
    exact corrected_factor (Finset.mem_filter.mp hp).2
  rw [totient_real, ← Finset.prod_erase_mul _ _ h2]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) N)]

def principalFraction (N : ℕ) : ℝ :=
  (N:ℝ) / (2 * N.totient * singularSeries N)

theorem fraction_nonneg (N : ℕ) : 0 ≤ principalFraction N :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (singularSeries_pos N).le)

theorem fraction_le {N : ℕ} (hN : N ≠ 0) (he : Even N) : principalFraction N ≤ 8/9 := by
  have ht : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [principalFraction,div_le_iff₀ (mul_pos (by positivity) (singularSeries_pos N))]
  have h := mul_le_mul primeProduct_strong (totient_corrected hN he)
    (by positivity : (0:ℝ) ≤ N / 2) (by linarith [primeProduct_lower] : 0 ≤ primeProduct)
  rw [singularSeries]
  linarith only [h]

theorem residual_fraction {N : ℕ} (hN : N ≠ 0) (he : Even N) {d : ℝ}
    (hd : 0.001602 ≤ d) : 0.000178 ≤ (1 - principalFraction N) * d := by
  have hp : (1:ℝ)/9 ≤ 1 - principalFraction N := by linarith [fraction_le hN he]
  exact (show (0.000178:ℝ) = (1/9)*0.001602 by norm_num).le.trans
    (mul_le_mul hp hd (by norm_num) (by linarith))

end SpectralChen
