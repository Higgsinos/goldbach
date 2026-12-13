import SpectralChen.FixedDivisors
import SpectralChen.LargeSieveCharacters

/-!
# Fourth moments of character polynomials at a fixed modulus

Squaring the polynomial first makes the coefficients of the resulting
Dirichlet polynomial accessible to the elementary divisor moment. We
keep the ambient modulus fixed throughout the Parseval estimate.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset
open scoped ComplexConjugate Classical

variable {r : ℕ} [NeZero r]

theorem fixed_fiber (M : ℕ) (a : ZMod r) :
    (((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card : ℝ) ≤ 1 + (M:ℝ)/r := by
  have hcard : ((Icc 1 M).filter (fun d : ℕ => (d : ZMod r) = a)).card ≤ M/r+1 := by
    rw [← card_range (M/r+1)]
    apply card_le_card_of_injOn (fun d => d/r)
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hd).1).2))
    · intro x hx y hy hxy
      have hv := congrArg ZMod.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      change x/r = y/r at hxy
      calc
        _ = x%r + r*(x/r) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hv, hxy, Nat.mod_add_div]
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos r)).mpr (by
    exact_mod_cast Nat.div_mul_le_self M r)

theorem finite_cauchy {α : Type*} (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖^2 ≤ s.card * ∑ i ∈ s, ‖b i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖)

def residueSum (M : ℕ) (b : ℕ → ℂ) (x : ZMod r) :=
  ∑ i ∈ Icc 1 M with (Nat.cast i : ZMod r) = x, conj (b i)

theorem charCoeff_residueSum (M : ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) :
    charCoeff (residueSum M b) χ = conj (twisted (Icc 1 M) b χ) := by
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  rw [twisted, map_sum, ← sum_fiberwise _ (fun i : ℕ => (i : ZMod r))]
  refine sum_congr rfl fun x _ => ?_
  rw [residueSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, (mem_filter.mp hi).2, mul_comm]

set_option maxHeartbeats 600000 in
theorem fixed_second (r : ℕ) [NeZero r] (M : ℕ) (b : ℕ → ℂ) :
    (∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 M) b χ‖^2) ≤
      ((r:ℝ)+M) * ∑ i ∈ Icc 1 M, ‖b i‖^2 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ r, ‖twisted (Icc 1 M) b χ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (r.totient:ℝ) * ∑ x ∈ residues r, ‖residueSum M b x‖^2 := by
      simpa only [charCoeff_residueSum, RCLike.norm_conj] using
        char_parseval (r:=r) (residueSum M b)
    _ ≤ (r:ℝ) * ∑ x : ZMod r, ‖residueSum M b x‖^2 := by
      exact mul_le_mul (by exact_mod_cast Nat.totient_le r)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by positivity) hr.le
    _ ≤ (r:ℝ) * ((1+M/(r:ℝ)) * ∑ i ∈ Icc 1 M, ‖b i‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      rw [← sum_fiberwise _ (fun i : ℕ => (i : ZMod r)), mul_sum]
      refine sum_le_sum fun x _ => ?_
      refine (finite_cauchy _ (fun i => conj (b i))).trans ?_
      simp only [RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (fixed_fiber M x) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']

def pairsOfProduct (s : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter (fun p => p.1*p.2 = n)

def squareCoeff (s : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ pairsOfProduct s n, a p.1 * a p.2

theorem pairsOfProduct_card (s : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (pairsOfProduct s n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hn.ne'⟩
  · intro p hp q hq he
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero (fun e => hn.ne'
      (by rw [← (mem_filter.mp hp).2, e, zero_mul]))
    rw [← he] at h
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos h)

theorem squareCoeff_bound (s : Finset ℕ) (a : ℕ → ℂ) {A : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) {n : ℕ} (hn : 0 < n) :
    ‖squareCoeff s a n‖ ≤ tau n * A^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ pairsOfProduct s n, A^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [norm_mul, sq]
      exact mul_le_mul (ha _ hu) (ha _ hv) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hu))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pairsOfProduct_card s hn)) (sq_nonneg _)

omit [NeZero r] in
theorem twisted_square (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ} (hs : s ⊆ Icc 1 X)
    (χ : DirichletCharacter ℂ r) :
    twisted s a χ ^ 2 = twisted (Icc 1 (X^2)) (squareCoeff s a) χ := by
  have hm : ∀ p ∈ s ×ˢ s, p.1*p.2 ∈ Icc 1 (X^2) := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hs hu)
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp (hs hv)
    exact mem_Icc.mpr ⟨Nat.mul_pos hu₁ hv₁, by rw [sq]; exact Nat.mul_le_mul hu₂ hv₂⟩
  rw [twisted, sq, sum_mul_sum,
    ← sum_product (f := fun p : ℕ × ℕ => a p.1 * χ p.1 * (a p.2 * χ p.2)),
    ← sum_fiberwise_of_maps_to (g := fun p => p.1*p.2) hm, twisted]
  refine sum_congr rfl fun n _ => ?_
  rw [squareCoeff, pairsOfProduct, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2, Nat.cast_mul, map_mul, mul_mul_mul_comm]

/-- A fourth moment at one modulus, with an explicit logarithmic factor. -/
theorem fourpoly (r : ℕ) [NeZero r] (s : Finset ℕ) (a : ℕ → ℂ) {X : ℕ}
    (hs : s ⊆ Icc 1 X) {A : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    (∑ χ ∈ primitiveChars r, ‖twisted s a χ‖^4) ≤
    ((r:ℝ)+X^2) * X^2 * (1 + Real.log ((X:ℝ)^2))^4 * A^4 := by
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖twisted (Icc 1 (X^2)) (squareCoeff s a) χ‖^2 := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← twisted_square s a hs, norm_pow, ← pow_mul]
    _ ≤ _ := by
      refine (fixed_second r (X^2) (squareCoeff s a)).trans ?_
      have hv : (∑ n ∈ Icc 1 (X^2), ‖squareCoeff s a n‖^2) ≤
          ((X:ℝ)^2 * (1+Real.log ((X:ℝ)^2))^4)*A^4 := by
        calc
          _ ≤ ∑ n ∈ Icc 1 (X^2), tau n ^ 2 * A^4 := by
            refine sum_le_sum fun n hn => ?_
            refine (pow_le_pow_left₀ (norm_nonneg _) (squareCoeff_bound s a ha
              (mem_Icc.mp hn).1) 2).trans_eq ?_
            ring
          _ ≤ _ := by
            rw [← sum_mul]
            have h := tau_moment (X^2) 2
            push_cast at h
            exact mul_le_mul_of_nonneg_right h (by positivity)
      push_cast
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (r:ℝ)+X^2)).trans_eq
        (by ring)

end SpectralChen.LargeSieve