import Second.Frames.BaseSpectrum
import Second.Frames.CRT

/-! Small-prime mask at the full base unit group, combined by products.
The principal coefficient and the total absolute coefficient mass are
computed before any analytic estimate. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

def baseAlpha (s : Finset ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ s, maskAlpha p N

def baseTensorCoeff (s : Finset ℕ) (N : ℕ) (ψ : LocalFamily s) : ℂ :=
  ∏ p : s, baseCoeff p.val N (ψ p)

def baseMask (s : Finset ℕ) (N n : ℕ) : ℝ :=
  if (N-n).Coprime (level s) then 1 else 0

theorem baseAlpha_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    0 ≤ baseAlpha s N := prod_nonneg fun p hp => maskAlpha_nonneg (hs p hp).two_le _

theorem baseTensorCoeff_principal {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    baseTensorCoeff s N (fun _ => 1) = (baseAlpha s N : ℂ) := by
  unfold baseTensorCoeff baseAlpha
  rw [Complex.ofReal_prod, ← prod_coe_sort s (fun p : ℕ => (maskAlpha p N : ℂ))]
  apply prod_congr rfl
  intro p hp
  letI : Fact p.val.Prime := ⟨hs p.val p.property⟩
  exact baseCoeff_principal (N : ZMod p.val)

theorem baseTensorCoeff_abs_sum {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    (∑ ψ : LocalFamily s, ‖baseTensorCoeff s N ψ‖) ≤ 2^s.card*baseAlpha s N := by
  unfold baseTensorCoeff baseAlpha
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun (p : s) (χ : DirichletCharacter ℂ p.val) =>
    ‖baseCoeff p.val N χ‖)]
  have hh := prod_le_prod₀ (s := (univ : Finset s))
    (f := fun p => ∑ χ : DirichletCharacter ℂ p.val, ‖baseCoeff p.val N χ‖)
    (g := fun p => 2*maskAlpha p.val N)
    (fun p _ => sum_nonneg fun χ _ => norm_nonneg _)
    (fun p _ => by
      letI : Fact p.val.Prime := ⟨hs p.val p.property⟩
      exact baseCoeff_abs_sum (N : ZMod p.val))
  refine hh.trans_eq ?_
  rw [prod_coe_sort s (fun p : ℕ => 2*maskAlpha p N), prod_mul_distrib, prod_const]

theorem baseTensor_expansion {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {N n : ℕ}
    (hn : n ≤ N) (hunit : n.Coprime (level s)) :
    (baseMask s N n : ℂ) = ∑ ψ : LocalFamily s, baseTensorCoeff s N ψ * localEval s ψ n := by
  have hcop : (N-n).Coprime (level s) ↔ ∀ p ∈ s, ¬ p ∣ N-n := by
    unfold level
    rw [Nat.coprime_prod_right_iff]
    exact ⟨fun h p hp => (hs p hp).coprime_iff_not_dvd.mp (h p hp).symm,
      fun h p hp => ((hs p hp).coprime_iff_not_dvd.mpr (h p hp)).symm⟩
  have hlocal (p : ℕ) : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => (Nat.modEq_iff_dvd' hn).1 h.symm, fun h => ((Nat.modEq_iff_dvd' hn).2 h).symm⟩
  have he : (baseMask s N n : ℂ) =
      ∏ p : s, (if (N : ZMod p.val) = n then 0 else 1 : ℂ) := by
    unfold baseMask
    by_cases h : (N-n).Coprime (level s)
    · rw [ite_eq_left h]
      push_cast
      symm
      exact prod_eq_one fun p _ => ite_eq_right (fun he => hcop.mp h p.val p.property ((hlocal p.val).mp he))
    · rw [ite_eq_right h]
      push_cast
      have hh := mt hcop.mpr h
      push Not at hh
      obtain ⟨p,hp,hdiv⟩ := hh
      symm
      exact prod_eq_zero (mem_univ ⟨p,hp⟩) (ite_eq_left ((hlocal p).mpr hdiv))
  rw [he]
  unfold baseTensorCoeff localEval
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : s) (χ : DirichletCharacter ℂ p.val) =>
    baseCoeff p.val N χ * χ n)]
  apply prod_congr rfl
  intro p hp
  letI : Fact p.val.Prime := ⟨hs p.val p.property⟩
  have hu : IsUnit (n : ZMod p.val) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hunit.of_dvd_right (dvd_prod_of_mem (fun p => p) p.property)
  exact local_mask_expansion (N : ZMod p.val) (n : ZMod p.val) hu

end
end Second.Frames
