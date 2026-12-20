import SpectralChen.Characters.GlobalCharacterMoment

/-!
# The short window in the character basis

Push the coefficients onto the unit classes of the actual modulus.  The
extension by zero makes the loss of a nonunit explicit, even on the diagonal.
The nonprincipal projection subtracts a rank-one term before any norm bound.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {f D : ℕ} [NeZero f]

/-- Coefficients on the unit group, extended by zero to the residue ring. -/
def residueSignal (s : Finset ℕ) (w : ℕ → ℂ) (c : ZMod f) : ℂ :=
  ∑ a ∈ s, if (a : ZMod f) = c ∧ IsUnit (a : ZMod f) then w a else 0

theorem residue_gram (s : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, if matchUnit f a b then conj (w a) * w b else 0 := by
  have expand (c : ZMod f) :
      ((‖residueSignal s w c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s,
        if (a : ZMod f) = c ∧ matchUnit f a b then conj (w a) * w b else 0 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      residueSignal, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : (a : ZMod f) = c
    · subst c
      by_cases hb : (b : ZMod f) = a
      · by_cases hu : IsUnit (a : ZMod f) <;> simp [hb, hu, matchUnit]
      · simp [hb, Ne.symm hb, matchUnit]
    · simp [ha]
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : matchUnit f a b <;> simp [h]

/-- Parseval for the unnormalised character transform. -/
theorem residue_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) =
      (f.totient : ℝ) * ∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [raw_pairs, Complex.ofReal_mul, Complex.ofReal_natCast, residue_gram]

/-- Squared norm orthogonal to the constants on the unit group. -/
def centeredEnergy (s : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) [NeZero f] : ℝ :=
  (∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2) -
    ‖twist s w (1 : DirichletCharacter ℂ f)‖ ^ 2 / (f.totient : ℝ)

theorem nonprincipal_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ f), ‖twist s w χ‖ ^ 2) =
      (f.totient : ℝ) * centeredEnergy s w f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  rw [centeredEnergy, mul_sub, mul_div_cancel₀ _ ht.ne', ← residue_parseval,
    ← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ f)), add_sub_cancel_right]

theorem centeredEnergy_le {s : Finset ℕ} (hf : Odd f) (hs : ∀ p ∈ s, Odd p)
    (hd : ∀ p ∈ s, p ≤ D) {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    centeredEnergy s w f ≤ mass s + spacing s D / f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  have h := second_moment hf hs hd hw
  rw [residue_parseval] at h
  exact (sub_le_self _ (by positivity)).trans (le_of_mul_le_mul_left h ht)

theorem centeredEnergy_nonneg (s : Finset ℕ) (w : ℕ → ℂ) :
    0 ≤ centeredEnergy s w f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  apply nonneg_of_mul_nonneg_right _ ht
  rw [← nonprincipal_parseval]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz on the orthogonal complement of the principal character. -/
theorem nonprincipal_mean (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ f), ‖twist s w χ‖) ≤
      (f.totient : ℝ) * Real.sqrt ((1 - 1 / (f.totient : ℝ)) * centeredEnergy s w f) := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase (1 : DirichletCharacter ℂ f))
    (fun _ => (1 : ℝ)) (fun χ => ‖twist s w χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, nonprincipal_parseval,
    card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at h
  rw [Nat.cast_sub (Nat.totient_pos.mpr (NeZero.pos f)), Nat.cast_one] at h
  rw [← div_le_iff₀' ht]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)

end SpectralChen.Intervals.Fourier
