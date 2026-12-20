import Second.Frames.TensorSpectrum
import Second.Frames.Gram

/-! The principal contribution and the nonprincipal Gram bound obtained
by summing absolute values over the complete tensor character family. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

variable {ι : Type*} (rows : Finset ι) (w : ι → ℝ) (n : ι → ℕ)

def spectralMoment (d e : Finset ℕ) (χ : Family d e) : ℂ :=
  ∑ x ∈ rows, (w x : ℂ) * tensorEval d e χ (n x)

def principalMass (d : Finset ℕ) : ℝ :=
  ∑ x ∈ rows, if ∀ p ∈ d, ¬ p ∣ n x then w x else 0

theorem principalMass_le (d : Finset ℕ) (hw : ∀ x ∈ rows, 0 ≤ w x) :
    principalMass rows w n d ≤ ∑ x ∈ rows, w x := by
  exact sum_le_sum fun x hx => by split_ifs <;> simp [hw x hx]

theorem tensor_principal_eval {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) (m : ℕ) :
    tensorEval d e (tensorPrincipal d e) m =
      if ∀ p ∈ d ∪ e, ¬ p ∣ m then 1 else 0 := by
  unfold tensorEval tensorPrincipal
  by_cases ha : ∀ p ∈ d ∪ e, ¬ p ∣ m
  · rw [ite_eq_left ha]
    apply prod_eq_one
    intro p hp
    have hp' : p.val.Prime := by
      rcases mem_union.mp p.property with h|h
      · exact (prime_mem_label hd h).1
      · exact (prime_mem_label he h).1
    apply MulChar.one_apply
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    exact ha p.val p.property
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨p,hp,hdiv⟩ := ha
    have hp' : p.Prime := by
      rcases mem_union.mp hp with h|h
      · exact (prime_mem_label hd h).1
      · exact (prime_mem_label he h).1
    refine prod_eq_zero (mem_univ ⟨p,hp⟩) ?_
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    exact not_not_intro hdiv

theorem gram_spectral_expansion {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (hn : ∀ x ∈ rows, w x ≠ 0 → n x ≤ N) :
    (gram rows w (fun d x => column N d (n x)) d e : ℂ) =
      ∑ χ : Family d e, tensorCoeff d e N χ * spectralMoment rows w n d e χ := by
  unfold gram spectralMoment
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  by_cases hzero : w x=0
  · simp [hzero]
  · rw [mul_assoc, ← Complex.ofReal_mul, tensor_expansion hd he (hn x hx hzero), mul_sum]
    apply sum_congr rfl
    intro χ _
    ring

theorem principal_term {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) :
    tensorCoeff d e N (tensorPrincipal d e) *
      spectralMoment rows w n d e (tensorPrincipal d e) =
        ((if d=e then principalMass rows w n d else 0 : ℝ):ℂ) := by
  rw [tensor_principal_coeff]
  by_cases h : d=e
  · subst e
    simp only [if_true, one_mul]
    unfold spectralMoment principalMass
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro x hx
    rw [tensor_principal_eval hd hd]
    simp only [union_self]
    split_ifs <;> simp
  · simp [h]

theorem gram_nonprincipal_bound {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (hn : ∀ x ∈ rows, w x ≠ 0 → n x ≤ N) :
    |gram rows w (fun d x => column N d (n x)) d e -
      (if d=e then principalMass rows w n d else 0)| ≤
      singleWeight d e *
      ∑ χ ∈ univ.erase (tensorPrincipal d e), ‖spectralMoment rows w n d e χ‖ := by
  have h := gram_spectral_expansion rows w n hd he hn
  rw [← sum_erase_add _ _ (mem_univ (tensorPrincipal d e)),
    principal_term rows w n hd he] at h
  have hh : ((gram rows w (fun d x => column N d (n x)) d e -
      (if d=e then principalMass rows w n d else 0) : ℝ):ℂ) =
        ∑ χ ∈ univ.erase (tensorPrincipal d e),
          tensorCoeff d e N χ * spectralMoment rows w n d e χ := by
    rw [Complex.ofReal_sub, h, add_sub_cancel_right]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hh]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun χ hχ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (tensorCoeff_norm hd he χ) (norm_nonneg _)

end
end Second.Frames

