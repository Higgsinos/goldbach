import SpectralChen.Liouville
import Mathlib.Algebra.Order.Chebyshev

/-!
# Orthogonality in the other divisor

At a fixed modulus we retain all the characters in a conductor block.
The same Fourier coefficient is used for every residue of the divisor
variable. The interval may move after the second moment is estimated.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
variable {q : ℕ} [NeZero q]

theorem residue_delta (χ ψ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a * conj (ψ a)) = if χ = ψ then (q.totient:ℂ) else 0 := by
  simp_rw [conj_char, ← MulChar.mul_apply]
  split
  · next h =>
    rw [h, mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · next h => exact MulChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.mp h)

def synthesis (S : Finset (DirichletCharacter ℂ q)) (b : DirichletCharacter ℂ q → ℂ)
    (a : ZMod q) : ℂ := ∑ χ ∈ S, b χ * χ a

theorem synthesis_parseval (S : Finset (DirichletCharacter ℂ q))
    (b : DirichletCharacter ℂ q → ℂ) :
    ∑ a : ZMod q, ‖synthesis S b a‖ ^ 2 = (q.totient:ℝ) * ∑ χ ∈ S, ‖b χ‖^2 := by
  have he (a : ZMod q) :
      ((‖synthesis S b a‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ S, ∑ ψ ∈ S, χ a * conj (ψ a) * (b χ * conj (b ψ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, synthesis, map_sum, sum_mul]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun χ hχ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, residue_delta]
  simp [ite_mul, hχ, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem block_fiber (D : ℕ) (a : ZMod q) :
    (((Ico D (2*D)).filter (fun d : ℕ => (d : ZMod q) = a)).card : ℝ) ≤ 1 + (D:ℝ)/q := by
  have hcard : ((Ico D (2*D)).filter (fun d : ℕ => (d : ZMod q) = a)).card ≤ D/q + 1 := by
    rw [← card_range (D/q+1)]
    apply card_le_card_of_injOn (fun d => (d-D)/q)
    · intro d hd
      have h := mem_Ico.mp (mem_filter.mp hd).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx y hy hxy
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨hy,hya⟩ := mem_filter.mp hy
      have he : ((x-D : ℕ) : ZMod q) = ((y-D : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (mem_Ico.mp hx).1, Nat.cast_sub (mem_Ico.mp hy).1, hxa, hya]
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      have hsub : x-D = y-D := by
        change (x-D)/q = (y-D)/q at hxy
        calc
          _ = (x-D)%q + q*((x-D)/q) := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [hv, hxy, Nat.mod_add_div]
      have h₁ := (mem_Ico.mp hx).1
      have h₂ := (mem_Ico.mp hy).1
      omega
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact (le_div_iff₀ (by exact_mod_cast NeZero.pos q)).mpr (by
    exact_mod_cast Nat.div_mul_le_self D q)

theorem block_sampling (D : ℕ) (F : ZMod q → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ d ∈ Ico D (2*D), F d ≤ (1 + (D:ℝ)/q) * ∑ a : ZMod q, F a := by
  rw [← sum_fiberwise _ (fun d : ℕ => (d:ZMod q)), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have he : (∑ d ∈ Ico D (2*D) with (Nat.cast d:ZMod q) = a, F d) =
      ∑ d ∈ Ico D (2*D) with (Nat.cast d:ZMod q) = a, F a := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (block_fiber D a) (hF a)

def divisorValue (S : Finset (DirichletCharacter ℂ q)) (N : ℕ)
    (b : DirichletCharacter ℂ q → ℂ) (d : ℕ) : ℂ :=
  synthesis S (fun χ => conj (χ N) * b χ) d / q.totient

/-- Parseval in the divisor variable for any set of characters of
the same modulus, in particular those in a block of conductors. -/
theorem dParseval (S : Finset (DirichletCharacter ℂ q)) (N D : ℕ)
    (b : DirichletCharacter ℂ q → ℂ) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q, ‖divisorValue S N b d‖ ^ 2 ≤
      (1 + (D:ℝ)/q) / q.totient * ∑ χ ∈ S, ‖b χ‖ ^ 2 := by
  let F := synthesis S (fun χ => conj (χ N) * b χ)
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have he (d : ℕ) : ‖divisorValue S N b d‖ ^ 2 = ‖F d‖^2 / (q.totient:ℝ)^2 := by
    simp [divisorValue, F, div_pow]
  have hc : ∑ χ ∈ S, ‖conj (χ N) * b χ‖ ^ 2 ≤ ∑ χ ∈ S, ‖b χ‖ ^ 2 := by
    apply sum_le_sum
    intro χ _
    rw [norm_mul, RCLike.norm_conj]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) _
  simp_rw [he]
  rw [← Finset.sum_div]
  have hb := block_sampling D (fun a => ‖F a‖^2) (fun _ => sq_nonneg _)
  have hfull := (Finset.sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun d => d.Coprime q) (Ico D (2*D))) (fun _ _ _ => sq_nonneg _)).trans hb
  unfold F at hfull
  rw [synthesis_parseval] at hfull
  apply le_trans (div_le_div_of_nonneg_right hfull (by positivity))
  calc
    _ = (1 + (D:ℝ)/q) / q.totient * ∑ χ ∈ S, ‖conj (χ N) * b χ‖ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- Arithmetic coefficients for a quotient interval before induction. -/
def quotientCoeff (N : ℕ) (J : Finset ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ J with n.Coprime N, (ArithmeticFunction.liouville n : ℂ) * χ n

def primitiveQuotient {r : ℕ} (N h : ℕ) (J : Finset ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ J with n.Coprime (N*h), (ArithmeticFunction.liouville n : ℂ) * χ n

omit [NeZero q] in
theorem quotient_induced {r h : ℕ} (N : ℕ) (J : Finset ℕ)
    (ξ : DirichletCharacter ℂ r) (hq : q = r*h) :
    quotientCoeff N J (changeLevel (show r ∣ q from ⟨h,hq⟩) ξ) =
      primitiveQuotient N h J ξ := by
  unfold quotientCoeff primitiveQuotient
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [induced_nat ξ hq]
  split_ifs <;> simp_all [Nat.coprime_mul_iff_right]

def conductorBlock (q : ℕ) (C : Finset ℕ) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor ∈ C)

theorem quotient_block_norm (N : ℕ) (J C : Finset ℕ) :
    (∑ χ ∈ conductorBlock q C, ‖quotientCoeff N J χ‖^2) =
      ∑ r ∈ q.divisors.attach, if r.val ∈ C then
        ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) J ξ‖^2 else 0 := by
  rw [conductorBlock, sum_filter, conductor_sum]
  refine sum_congr rfl fun r _ => ?_
  have hd := Nat.dvd_of_mem_divisors r.property
  have hq := (Nat.mul_div_cancel' hd).symm
  by_cases hc : r.val ∈ C
  · rw [ite_eq_left hc]
    refine sum_congr rfl fun ξ hξ => ?_
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    rw [induced_conductor ξ hp hd, quotient_induced N J ξ hq, ite_eq_left hc]
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro ξ hξ
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    rw [induced_conductor ξ hp hd, ite_eq_right hc]

theorem dParseval_quotient (N D : ℕ) (J C : Finset ℕ) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q,
        ‖divisorValue (conductorBlock q C) N (quotientCoeff N J) d‖ ^ 2 ≤
      (1 + (D:ℝ)/q) / q.totient * ∑ r ∈ q.divisors.attach, if r.val ∈ C then
        ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) J ξ‖^2 else 0 := by
  rw [← quotient_block_norm]
  exact dParseval _ _ _ _

omit [NeZero q] in
theorem divisor_additive (S : Finset (DirichletCharacter ℂ q)) (N d : ℕ)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    divisorValue S N (quotientCoeff N (Ico i j)) d +
    divisorValue S N (quotientCoeff N (Ico j k)) d =
    divisorValue S N (quotientCoeff N (Ico i k)) d := by
  have he (χ : DirichletCharacter ℂ q) :
      quotientCoeff N (Ico i j) χ + quotientCoeff N (Ico j k) χ =
        quotientCoeff N (Ico i k) χ := by
    simp only [quotientCoeff, sum_filter]
    exact sum_Ico_consecutive _ hij hjk
  simp only [divisorValue, synthesis, ← add_div, ← sum_add_distrib,
    ← add_mul, ← mul_add, he]

end SpectralChen.LargeSieve
