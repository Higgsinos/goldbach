import Second.Frames.Columns
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Exact local multiplicative spectra of a column and its square, on the
complete unit group with its zero extension. -/

open scoped BigOperators Classical
open Finset

namespace Second.Frames
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def unitColumn (a x : ZMod p) : ℂ :=
  ((1 : DirichletCharacter ℂ p) x -
    ((p:ℂ)-1)*(if a=x then 1 else 0)) / (Real.sqrt ((p:ℝ)-2):ℂ)

def firstCoeff (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if χ=1 then 0 else -χ a⁻¹ / (Real.sqrt ((p:ℝ)-2):ℂ)

def squareCoeff (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if χ=1 then 1 else ((p:ℂ)-3)/((p:ℂ)-2)*χ a⁻¹

theorem character_norm_unit (χ : DirichletCharacter ℂ p) (a : ZMod p)
    (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨a,rfl⟩ := ha
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity a)

theorem firstCoeff_norm (hp : 3 ≤ p) (a : ZMod p) (ha : IsUnit a)
    (χ : DirichletCharacter ℂ p) :
    ‖firstCoeff p a χ‖ ≤ localH p := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < Real.sqrt ((p:ℝ)-2) := Real.sqrt_pos.2 (by linarith)
  unfold firstCoeff localH
  split_ifs
  · simp
  rw [norm_div, norm_neg, character_norm_unit p χ _ (ha.inv), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs]

theorem firstCoeff_principal (a : ZMod p) : firstCoeff p a 1 = 0 := by
  simp [firstCoeff]

theorem squareCoeff_principal (a : ZMod p) : squareCoeff p a 1 = 1 := by simp [squareCoeff]

theorem squareCoeff_norm (hp : 3 ≤ p) (a : ZMod p) (ha : IsUnit a)
    (χ : DirichletCharacter ℂ p) :
    ‖squareCoeff p a χ‖ ≤ 1 := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold squareCoeff
  split_ifs
  · simp
  rw [norm_mul, character_norm_unit p χ _ ha.inv, mul_one, norm_div]
  have hr (k : ℝ) : ‖(p:ℂ)-(k:ℂ)‖ = |(p:ℝ)-k| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, hr, hr,
    abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem unitColumn_expansion (hp : 3 ≤ p) (a x : ZMod p) (ha : IsUnit a) :
    unitColumn p a x = ∑ χ : DirichletCharacter ℂ p, firstCoeff p a χ * χ x := by
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
  have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
    rw [Nat.totient_prime Fact.out]
    exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
  rw [htot] at hs
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hden : (Real.sqrt ((p:ℝ)-2):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith : 0 < (p:ℝ)-2)).ne'
  have hs' (χ : DirichletCharacter ℂ p) :
      firstCoeff p a χ * χ x =
        ((if χ=1 then 1 else 0) * χ x - χ a⁻¹ * χ x) /
          (Real.sqrt ((p:ℝ)-2):ℂ) := by
    unfold firstCoeff
    split_ifs with h
    · subst χ
      rw [MulChar.one_apply ha.inv]
      ring
    · ring
  rw [sum_congr rfl (fun χ _ => hs' χ), ← sum_div, sum_sub_distrib, hs]
  have he : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
  rw [he]
  unfold unitColumn
  split_ifs <;> ring

theorem unitColumn_square_expansion (hp : 3 ≤ p) (a x : ZMod p) (ha : IsUnit a) :
    (unitColumn p a x)^2 =
      ∑ χ : DirichletCharacter ℂ p, squareCoeff p a χ * χ x := by
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
  have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
    rw [Nat.totient_prime Fact.out]
    exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
  rw [htot] at hs
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hden : (p:ℂ)-2 ≠ 0 := by
    exact_mod_cast (show (p:ℝ)-2 ≠ 0 by linarith)
  have hr : (Real.sqrt ((p:ℝ)-2):ℂ)^2 = (p:ℂ)-2 := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ (p:ℝ)-2)
  have he (χ : DirichletCharacter ℂ p) :
      squareCoeff p a χ * χ x =
        ((if χ=1 then 1 else 0) * χ x +
          ((p:ℂ)-3)*χ a⁻¹*χ x)/((p:ℂ)-2) := by
    unfold squareCoeff
    split_ifs with h
    · subst χ
      rw [MulChar.one_apply ha.inv]
      field_simp
      ring
    · ring
  rw [sum_congr rfl (fun χ _ => he χ), ← sum_div, sum_add_distrib]
  have hmul : (∑ χ : DirichletCharacter ℂ p, ((p:ℂ)-3)*χ a⁻¹*χ x) =
      ((p:ℂ)-3)*(∑ χ : DirichletCharacter ℂ p, χ a⁻¹*χ x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ _
    ring
  have hone : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
  rw [hmul, hs, hone]
  unfold unitColumn
  rw [div_pow, hr]
  by_cases hx : a=x
  · subst x
    rw [MulChar.one_apply ha]
    simp
    ring
  · rw [ite_eq_right hx]
    by_cases hu : IsUnit x
    · rw [MulChar.one_apply hu]
      simp [hx]
    · rw [MulChar.map_nonunit _ hu]
      simp [hx]

end
end Second.Frames


