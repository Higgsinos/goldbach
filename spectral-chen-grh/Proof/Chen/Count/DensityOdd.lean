import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two telescoping inequalities on finite sets of odd numbers. -/
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

theorem harmonic_odd (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ d ∈ s, Odd d ∧ (d:ℝ) ≤ a) :
    ∑ d ∈ s, (d:ℝ)⁻¹ ≤ 1 + log a / 2 := by
  induction s using Finset.induction_on_max generalizing a with
  | empty =>
    rw [sum_empty]
    linarith only [log_nonneg ha]
  | insert p s hm ih =>
    obtain ⟨ho,hpa⟩ := hs p (mem_insert_self _ _)
    have hpo : p % 2 = 1 := Nat.odd_iff.mp ho
    have hd : ∀ d ∈ s, Odd d ∧ (d:ℝ) ≤ (p:ℝ) - 2 := by
      intro d hds
      have hdo := (hs d (mem_insert_of_mem hds)).1
      have := Nat.odd_iff.mp hdo
      have := hm d hds
      exact ⟨hdo, le_sub_iff_add_le.mpr (by exact_mod_cast (show d + 2 ≤ p by omega))⟩
    rw [sum_insert (fun h => (hm p h).false)]
    by_cases h : p = 1
    · have he : s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hds
        have := (hd d hds).2
        subst p
        norm_num at this
        linarith only [this, Nat.cast_nonneg (α := ℝ) d]
      rw [he, sum_empty, h, Nat.cast_one, inv_one]
      linarith only [log_nonneg ha]
    have hp : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hl := log_le_sub_one_of_pos (show 0 < ((p:ℝ) - 2) / p by
      apply div_pos <;> linarith)
    rw [log_div (by linarith) (by linarith), sub_div, div_self (by linarith),
      div_eq_mul_inv] at hl
    linarith only [hl, ih (p-2) (by linarith) hd, log_le_log (by linarith) hpa]

private lemma product_odd_aux (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ a) :
    (a+1)/(2*a) ≤ ∏ p ∈ s, ((1 - 1 / ((p:ℝ)-1)) * (1 + (p:ℝ)⁻¹)) := by
  induction s using Finset.induction_on_max generalizing a with
  | empty =>
    rw [prod_empty, div_le_iff₀ (by linarith)]
    linarith only [ha]
  | insert p s hm ih =>
    obtain ⟨ho,hp,hpa⟩ := hs p (mem_insert_self _ _)
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have hd : ∀ d ∈ s, Odd d ∧ 3 ≤ d ∧ (d:ℝ) ≤ (p:ℝ) - 2 := by
      intro d hds
      obtain ⟨hdo,h3,-⟩ := hs d (mem_insert_of_mem hds)
      have := Nat.odd_iff.mp hdo
      have := Nat.odd_iff.mp ho
      have := hm d hds
      exact ⟨hdo, h3, le_sub_iff_add_le.mpr (by exact_mod_cast (show d + 2 ≤ p by omega))⟩
    rw [prod_insert (fun h => (hm p h).false)]
    have h₁ : (0:ℝ) < p - 1 := by linarith
    have h₂ : (0:ℝ) < p - 2 := by linarith
    have h₀ : (0:ℝ) < p := by linarith
    calc
      _ ≤ ((p:ℝ)+1)/(2*p) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        linarith only [hpa]
      _ = (1 - 1 / ((p:ℝ)-1)) * (1 + (p:ℝ)⁻¹) * (((p:ℝ)-2+1)/(2*(p-2))) := by
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (ih (p-2) (by linarith) hd)
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one h₁).mpr (by linarith))) (by positivity)

theorem product_odd (s : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ a) :
    1 / 2 ≤ (∏ p ∈ s, (1 - 1 / ((p:ℝ)-1))) * ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  rw [← prod_mul_distrib]
  apply le_trans _ (product_odd_aux s a ha hs)
  rw [le_div_iff₀ (by linarith)]
  linarith

end SignedReflection.Packets.Quantitative.LocalProduct
