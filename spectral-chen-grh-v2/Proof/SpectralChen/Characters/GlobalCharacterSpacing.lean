import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spacing of the middle-prime variable

On odd inputs a congruence modulo odd `f` has spacing at least `2*f`.
The proof sums square-root differences, so no prime-count estimate
is needed for this part of the three-prime remainder.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset
open scoped Classical ComplexConjugate

variable {s : Finset ℕ} {a b f D : ℕ}

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / (p : ℝ)

def spacing (s : Finset ℕ) (D : ℕ) : ℝ :=
  2 * ∑ p ∈ s, (Real.sqrt ((D : ℝ) / p) - 1)

def collision (f a b : ℕ) : ℝ :=
  if (a : ZMod f) = b then (1 / Real.sqrt a) * (1 / Real.sqrt b) else 0

private theorem odd_distance (hf : Odd f) (ha : Odd a) (hb : Odd b)
    (hab : a < b) (he : (a : ZMod f) = b) : a + 2*f ≤ b := by
  have h₂ : a ≡ b [MOD 2] := (Nat.odd_iff.mp ha).trans (Nat.odd_iff.mp hb).symm
  have hdiv := (Nat.coprime_two_left.mpr hf).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hab.le).mp h₂)
    ((Nat.modEq_iff_dvd' hab.le).mp ((ZMod.natCast_eq_natCast_iff a b f).mp he))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdiv
  omega

private theorem sqrt_step (h : a + 2*f ≤ b) (hf : 0 < f) :
    (f : ℝ) * (1 / Real.sqrt b) ≤ Real.sqrt b - Real.sqrt a := by
  have hb : 0 < b := by omega
  have hb' : 0 < Real.sqrt b := by positivity
  have h' : (a : ℝ) + 2*f ≤ b := by exact_mod_cast h
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hb']
  nlinarith [Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity),
    sq_nonneg (Real.sqrt b - Real.sqrt a)]

theorem sqrt_progression (hf : Odd f) (ha : Odd a) (had : a ≤ D)
    (hs : ∀ b ∈ s, Odd b ∧ a < b ∧ b ≤ D ∧ (a : ZMod f) = b) :
    (f : ℝ) * (∑ b ∈ s, 1 / Real.sqrt b) ≤ Real.sqrt D - Real.sqrt a := by
  induction s using Finset.induction_on_max generalizing D with
  | empty =>
    simp only [sum_empty, mul_zero]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast had))
  | insert b s hlt ih =>
    obtain ⟨hb, hab, hbd, he⟩ := hs b (mem_insert_self _ _)
    have h := odd_distance hf ha hb hab he
    have h₁ := ih (D := b - 2*f) (by omega) (by
      intro c hc
      obtain ⟨hc', hac, _, he'⟩ := hs c (mem_insert_of_mem hc)
      have := odd_distance hf hc' hb (hlt c hc) (he'.symm.trans he)
      exact ⟨hc', hac, by omega, he'⟩)
    have h₂ := sqrt_step (a := b-2*f) (b := b) (f := f) (by omega)
      (by obtain ⟨k,hk⟩ := hf; omega)
    rw [sum_insert (show b ∉ s from fun h => (hlt b h).false),mul_add]
    linarith [Real.sqrt_le_sqrt (show (b:ℝ) ≤ D by exact_mod_cast hbd)]

private def above (f a b : ℕ) : ℝ :=
  if a < b ∧ (a : ZMod f) = b then (1 / Real.sqrt a) * (1 / Real.sqrt b) else 0

private theorem above_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    (ha : a ∈ s) :
    (∑ b ∈ s, above f a b) ≤ (Real.sqrt ((D:ℝ) / a) - 1) / f := by
  have hf' : 0 < f := by obtain ⟨k,hk⟩ := hf; omega
  have ha' : 0 < a := by obtain ⟨k,hk⟩ := hs a ha; omega
  have hra : 0 < Real.sqrt a := by positivity
  have h := sqrt_progression (s := s.filter (fun b => a < b ∧ (a : ZMod f) = b))
    hf (hs a ha) (hd a ha) (by
      intro b hb
      obtain ⟨hb',hab,he⟩ := mem_filter.mp hb
      exact ⟨hs _ hb',hab,hd _ hb',he⟩)
  unfold above
  rw [← sum_filter, ← mul_sum, Real.sqrt_div (by positivity)]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < f)).mpr
  rw [mul_assoc, one_div, inv_mul_eq_div, show Real.sqrt D / Real.sqrt a - 1 = (Real.sqrt D - Real.sqrt a) / Real.sqrt a by rw [sub_div, div_self hra.ne']]
  exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact h) hra.le

theorem collision_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D) :
    (∑ a ∈ s, ∑ b ∈ s, collision f a b) ≤ mass s + spacing s D / f := by
  have he (a b : ℕ) : collision f a b =
      (if a = b then 1 / (a:ℝ) else 0) + above f a b + above f b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [collision, above, h, h.ne, not_lt.mpr h.le]
    · subst b
      simp [collision, above]
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    · simp [collision, above, h, h.ne', not_lt.mpr h.le, eq_comm, mul_comm]
  have h₀ : (∑ a ∈ s, ∑ b ∈ s, above f a b) ≤
      ∑ a ∈ s, (Real.sqrt ((D:ℝ)/a)-1)/f :=
    sum_le_sum fun _ ha => above_bound hf hs hd ha
  rw [← sum_div] at h₀
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun a b => above f b a)]
  have hdiag : (∑ a ∈ s, ∑ b ∈ s, if a=b then 1 / (a : ℝ) else 0) = mass s := by
    apply sum_congr rfl
    intro a ha
    simp [ha]
  rw [hdiag, spacing, mul_div_assoc]
  linarith

end SpectralChen.Intervals.Fourier
