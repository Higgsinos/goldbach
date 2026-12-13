import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Primitive characters and additive samples

We compute the Gauss norm by extracting one additive Fourier coefficient.
The argument works for composite moduli and uses no analytic properties
of Dirichlet L-functions.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open scoped ComplexConjugate
open DirichletCharacter
variable {r : ℕ} [NeZero r]

open scoped Classical

def residues (r : ℕ) [NeZero r] : Finset (ZMod r) := Finset.univ.filter IsUnit
def primitiveChars (r : ℕ) : Finset (DirichletCharacter ℂ r) :=
  Finset.univ.filter IsPrimitive

theorem additive_delta (a : ZMod r) :
    (∑ x : ZMod r, ZMod.stdAddChar (x*a) * conj (ZMod.stdAddChar x)) =
      if a = 1 then (r:ℂ) else 0 := by
  have he (x : ZMod r) : ZMod.stdAddChar (x*a) * conj (ZMod.stdAddChar x) =
      ZMod.stdAddChar (x*(a-1)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, mul_one, sub_eq_add_neg]
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r)]
  simp [sub_eq_zero, ZMod.card]

omit [NeZero r] in
theorem conj_char (χ : DirichletCharacter ℂ r) (a : ZMod r) :
    conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a

theorem gauss_norm_sq {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = r := by
  let e : AddChar (ZMod r) ℂ := ZMod.stdAddChar
  have aux : (∑ x : ZMod r, gaussSum χ (e.mulShift x) * conj (e x)) = (r:ℂ) := by
    simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [e, additive_delta]
  have he (x : ZMod r) : gaussSum χ (e.mulShift x) * conj (e x) =
      gaussSum χ e * conj (χ x * e x) := by
    rw [gaussSum_mulShift_of_isPrimitive e hχ, map_mul, conj_char]
    ring
  simp_rw [he, ← Finset.mul_sum, ← map_sum] at aux
  change gaussSum χ e * conj (gaussSum χ e) = _ at aux
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at aux
  exact_mod_cast aux

def charCoeff (f : ZMod r → ℂ) (χ : DirichletCharacter ℂ r) :=
  ∑ a ∈ residues r, conj (χ a) * f a

theorem char_delta {a : ZMod r} (ha : IsUnit a) (b : ZMod r) :
    (∑ χ : DirichletCharacter ℂ r, conj (χ a) * χ b) =
      if a = b then (r.totient : ℂ) else 0 := by
  have hinv : Ring.inverse a = a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [conj_char, MulChar.inv_apply, hinv]
  exact sum_char_inv_mul_char_eq ℂ ha b

theorem char_parseval (f : ZMod r → ℂ) :
    (∑ χ : DirichletCharacter ℂ r, ‖charCoeff f χ‖ ^ 2) =
      (r.totient : ℝ) * ∑ a ∈ residues r, ‖f a‖ ^ 2 := by
  have hex (χ : DirichletCharacter ℂ r) :
      ((‖charCoeff f χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ residues r, ∑ b ∈ residues r, (conj (χ a) * χ b) * (f a * conj (f b)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, charCoeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, starRingEnd_self_apply]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Finset.mul_sum]
  simp_rw [hex]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  have hu := (Finset.mem_filter.mp ha).2
  simp_rw [← Finset.sum_mul, char_delta hu]
  simp [ite_mul, ha, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def additiveImage (r : ℕ) [NeZero r] (s : Finset ℕ) (b : ℕ → ℂ) (a : ZMod r) :=
  ∑ n ∈ s, b n * ZMod.stdAddChar ((n : ZMod r) * a)

def twisted (s : Finset ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ r) :=
  ∑ n ∈ s, b n * χ n

theorem primitive_transform {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive)
    (s : Finset ℕ) (b : ℕ → ℂ) :
    charCoeff (additiveImage r s b) χ = twisted s b χ * gaussSum χ⁻¹ ZMod.stdAddChar := by
  unfold charCoeff residues
  rw [Finset.sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  simp only [additiveImage, Finset.mul_sum]
  rw [Finset.sum_comm, twisted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod r)
  rw [inv_inv] at he
  rw [mul_assoc, ← he, gaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_char, AddChar.mulShift_apply, mul_left_comm]

theorem primitive_bound (s : Finset ℕ) (b : ℕ → ℂ) :
    (r:ℝ) / r.totient * (∑ χ ∈ primitiveChars r, ‖twisted s b χ‖^2) ≤
      ∑ a ∈ residues r, ‖additiveImage r s b a‖ ^ 2 := by
  have ht : 0 < (r.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_comm _ (r.totient:ℝ), ← char_parseval,
    Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (primitiveChars r)) (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro χ h
  have hχ : χ.IsPrimitive := (Finset.mem_filter.mp h).2
  rw [primitive_transform hχ, norm_mul, mul_pow, gauss_norm_sq hχ.inv, mul_comm]

end SpectralChen.LargeSieve
