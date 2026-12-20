import Second.Frames.LocalSpectrum

/-! The small-group mask on units. The principal coefficient is retained
exactly and the absolute mass is bounded before taking spectral moments. -/

open scoped BigOperators Classical
open Finset

namespace Second.Frames
noncomputable section

def maskAlpha (p : ℕ) (a : ZMod p) : ℝ :=
  if IsUnit a then 1-1/((p:ℝ)-1) else 1

def baseCoeff (p : ℕ) (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if IsUnit a then (if χ=1 then 1 else 0)-χ a⁻¹/((p:ℂ)-1)
  else if χ=1 then 1 else 0

theorem baseCoeff_principal {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    baseCoeff p a 1 = (maskAlpha p a : ℂ) := by
  unfold baseCoeff maskAlpha
  by_cases ha : IsUnit a
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left rfl, MulChar.one_apply ha.inv]
    push_cast
    rfl
  · rw [ite_eq_right ha, ite_eq_right ha]
    norm_num

theorem maskAlpha_nonneg {p : ℕ} (hp : 2 ≤ p) (a : ZMod p) :
    0 ≤ maskAlpha p a := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold maskAlpha
  split_ifs
  · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · norm_num

theorem baseCoeff_abs_sum {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ χ : DirichletCharacter ℂ p, ‖baseCoeff p a χ‖) ≤ 2*maskAlpha p a := by
  have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  by_cases ha : IsUnit a
  · have hα : 0 ≤ maskAlpha p a := maskAlpha_nonneg hp a
    rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ p)),
      baseCoeff_principal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
    have hnon (χ : DirichletCharacter ℂ p)
        (hχ : χ ∈ univ.erase (1 : DirichletCharacter ℂ p)) :
        ‖baseCoeff p a χ‖ = 1/((p:ℝ)-1) := by
      have hχ' := (mem_erase.mp hχ).1
      rw [baseCoeff, ite_eq_left ha, ite_eq_right hχ', zero_sub, norm_neg, norm_div,
        character_norm_unit p χ _ ha.inv]
      rw [← Complex.ofReal_natCast, show (1:ℂ) = ((1:ℝ):ℂ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [sum_congr rfl hnon, sum_const, nsmul_eq_mul]
    have hcard : Fintype.card (DirichletCharacter ℂ p) = p-1 := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        Nat.totient_prime Fact.out]
    rw [card_erase_of_mem (mem_univ _), card_univ, hcard]
    have hcast : (((p-1-1 : ℕ)) : ℝ) = (p:ℝ)-2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
      ring
    rw [hcast, maskAlpha, ite_eq_left ha]
    have he : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp [he]
    ring_nf
    exact le_rfl
  · unfold baseCoeff maskAlpha
    simp only [ite_eq_right ha]
    have hsum : (∑ χ : DirichletCharacter ℂ p, ‖(if χ = 1 then 1 else 0 : ℂ)‖) = 1 := by
      simp [apply_ite]
    rw [hsum]
    norm_num

theorem local_mask_expansion {p : ℕ} [Fact p.Prime] (a x : ZMod p) (hx : IsUnit x) :
    (if a=x then 0 else 1 : ℂ) =
      ∑ χ : DirichletCharacter ℂ p, baseCoeff p a χ * χ x := by
  by_cases ha : IsUnit a
  · have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
      rw [Nat.totient_prime Fact.out]
      exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
    have hden : (p:ℂ)-1 ≠ 0 := by
      exact_mod_cast (show (p:ℝ)-1 ≠ 0 by
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
        linarith)
    rw [htot] at hs
    have hh (χ : DirichletCharacter ℂ p) :
        baseCoeff p a χ * χ x = (if χ=1 then 1 else 0)*χ x -
          (χ a⁻¹ * χ x)/((p:ℂ)-1) := by
      rw [baseCoeff, ite_eq_left ha]
      ring
    rw [sum_congr rfl (fun χ _ => hh χ), sum_sub_distrib, ← sum_div, hs]
    have hone : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
    rw [hone, MulChar.one_apply hx]
    split_ifs <;> simp [hden]
  · have he : a ≠ x := fun h => ha (h.symm ▸ hx)
    rw [ite_eq_right he]
    simp_rw [baseCoeff, ite_eq_right ha]
    simp [MulChar.one_apply hx]

end
end Second.Frames


