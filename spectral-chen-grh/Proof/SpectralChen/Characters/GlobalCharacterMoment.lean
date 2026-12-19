import SpectralChen.Characters.GlobalCharacterSpacing

/-!
# Character second moments at one modulus

The expansion keeps the diagonal unit test, including when a prime
in the first window divides the modulus. Only the ensuing absolute
bound drops this test. All sums are finite.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {s : Finset ℕ} {f D : ℕ} [NeZero f]

def twist (s : Finset ℕ) (w : ℕ → ℂ) (χ : DirichletCharacter ℂ f) :=
  ∑ a ∈ s, w a * χ a

def matchUnit (f a b : ℕ) : Prop :=
  IsUnit (a : ZMod f) ∧ (a : ZMod f) = b

theorem delta (a b : ℕ) :
    (∑ χ : DirichletCharacter ℂ f, conj (χ a) * χ b) =
      if matchUnit f a b then (f.totient : ℂ) else 0 := by
  by_cases ha : IsUnit (a : ZMod f)
  · have hinv : Ring.inverse (a : ZMod f) = (a : ZMod f)⁻¹ := by
      generalize (a : ZMod f) = x at *
      obtain ⟨u, rfl⟩ := ha
      rw [Ring.inverse_unit, ZMod.inv_coe_unit]
    have conj_eq (χ : DirichletCharacter ℂ f) :
        conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a
    simp_rw [conj_eq, MulChar.inv_apply, hinv, matchUnit, and_iff_right ha]
    exact sum_char_inv_mul_char_eq ℂ ha _
  · simp [matchUnit, ha, fun (χ : DirichletCharacter ℂ f) => MulChar.map_nonunit χ ha]

theorem raw_pairs (s : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2 : ℝ) : ℂ) =
      (f.totient : ℂ) * ∑ a ∈ s, ∑ b ∈ s,
        if matchUnit f a b then conj (w a) * w b else 0 := by
  have hex (χ : DirichletCharacter ℂ f) :
      ((‖twist s w χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, (conj (χ a) * χ b) * (conj (w a) * w b) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, twist, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hex]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul, delta]
  split <;> simp

theorem second_moment (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) ≤
      (f.totient : ℝ) * (mass s + spacing s D / f) := by
  have h := congrArg (fun z : ℂ => ‖z‖) (raw_pairs (f := f) s w)
  rw [Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), norm_mul,
    Complex.norm_natCast] at h
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (collision_bound hf hs hd)
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun a ha => ?_
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun b hb => ?_
  split
  · next hab =>
      rw [norm_mul, Complex.norm_conj, collision, ite_eq_left hab.2]
      exact mul_le_mul (hw a ha) (hw b hb) (norm_nonneg _) (by positivity)
  · rw [norm_zero, collision]
    split <;> positivity

theorem second_moment_mean (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) / (f.totient : ℝ) ≤
      mass s + spacing s D / f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  rw [div_le_iff₀ ht,mul_comm]
  exact second_moment hf hs hd hw


theorem subset_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (C : Finset (DirichletCharacter ℂ f)) :
    (∑ χ ∈ C, ‖twist s w χ‖) ≤
      Real.sqrt ((C.card : ℝ) * (f.totient : ℝ)) *
        Real.sqrt (mass s + spacing s D / f) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun χ => ‖twist s w χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ C)
    (fun _ _ _ => sq_nonneg _)).trans (second_moment hf hs hd hw)

theorem weighted_subset_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p)
    (hd : ∀ p ∈ s, p ≤ D) {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (C : Finset (DirichletCharacter ℂ f)) (A R : DirichletCharacter ℂ f → ℂ)
    {u v : ℝ} (hu : 0 ≤ u) (hA : ∀ χ ∈ C, ‖A χ‖ ≤ u) (hR : ∀ χ ∈ C, ‖R χ‖ ≤ v) :
    ‖∑ χ ∈ C, A χ * R χ ^ 2 * twist s w χ‖ ≤
      u * v ^ 2 * (Real.sqrt ((C.card : ℝ) * (f.totient : ℝ)) *
        Real.sqrt (mass s + spacing s D / f)) := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (subset_bound hf hs hd hw C) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA χ hχ) (pow_le_pow_left₀ (norm_nonneg _) (hR χ hχ) 2)
      (sq_nonneg _) hu) (norm_nonneg _)

end SpectralChen.Intervals.Fourier
