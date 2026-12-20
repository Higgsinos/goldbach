import Second.Frames.AsymFrame

/-! The Gram matrix of the true masked ordered sample. Its joint principal
frequency is exact. All other frequencies are bounded in absolute value
before summing over the small base characters. -/

open scoped BigOperators Classical
open Finset

namespace Second.Frames.AsymFrame
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable (f : AsymFrame) (N : ℕ)

def maskedWeight (f : AsymFrame) (N K : ℕ) (α : ℝ) (i : Triple) : ℝ :=
  if (N-prod i).Coprime K then f.density N i / (α*((N:ℝ)/6)) else 0

def jointMoment (s d e : Finset ℕ)
    (ψ : LocalFamily s) (χ : Family d e) : ℂ :=
  ∑ i ∈ f.sample, (f.density N i : ℂ) *
    localEval s ψ (prod i) * tensorEval d e χ (prod i)

def principalOrdered (d : Finset ℕ) : ℝ :=
  principalMass (f.sample) (f.density N) prod d / ((N:ℝ)/6)

def jointGram (s d e : Finset ℕ) : ℝ :=
  gram (f.sample) (maskedWeight f N (level s) (baseAlpha s N))
    (fun d i => column N d (prod i)) d e

theorem principalOrdered_le (d : Finset ℕ) (hf : f.nonnegative) (hM : (∑ i ∈ f.sample, f.density N i)/((N:ℝ)/6) ≤ M) :
    principalOrdered f N d ≤ M := by
  unfold principalOrdered
  refine (div_le_div_of_nonneg_right
    (principalMass_le (f.sample) (f.density N) prod d (fun i hi => f.density_nonneg N hf hi))
    (by positivity)).trans hM

theorem joint_gram_expansion {s d e : Finset ℕ} {U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N)
    (hunit : ∀ i ∈ f.sample, (prod i).Coprime (level s)) :
    ((baseAlpha s N*((N:ℝ)/6)*jointGram f N s d e : ℝ):ℂ) =
      ∑ ψ : LocalFamily s, ∑ χ : Family d e,
        baseTensorCoeff s N ψ * tensorCoeff d e N χ * jointMoment f N s d e ψ χ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold jointGram gram jointMoment
  rw [mul_sum, Complex.ofReal_sum]
  simp only [mul_sum]
  simp_rw [sum_comm (t := f.sample)]
  apply sum_congr rfl
  intro i hi
  have hscale : baseAlpha s N*((N:ℝ)/6)*maskedWeight f N (level s) (baseAlpha s N) i =
      f.density N i * baseMask s N (prod i) := by
    unfold maskedWeight baseMask
    split_ifs
    · field_simp [hα.ne', hN'.ne']
    · ring
  rw [← mul_assoc, ← mul_assoc, hscale, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul]
  by_cases hn : prod i ≤ N
  · have hcols : (column N d (prod i) : ℂ) * (column N e (prod i) : ℂ) =
        ∑ χ : Family d e, tensorCoeff d e N χ * tensorEval d e χ (prod i) := by
      rw [← Complex.ofReal_mul, tensor_expansion hd he hn]
    rw [show (f.density N i : ℂ) * (baseMask s N (prod i) : ℂ) *
          (column N d (prod i):ℂ) * (column N e (prod i):ℂ) =
        (f.density N i : ℂ) * (baseMask s N (prod i):ℂ) *
          ((column N d (prod i):ℂ) * (column N e (prod i):ℂ)) by ring,
      baseTensor_expansion hs hn (hunit i hi), hcols]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ψ _
    apply sum_congr rfl
    intro χ _
    ring
  · have hz := f.density_zero hN (not_le.mp hn).le
    simp [hz]

theorem joint_principal_value {s d e : Finset ℕ} {U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hunit : ∀ i ∈ f.sample, (prod i).Coprime (level s)) :
    baseTensorCoeff s N (fun _ => 1) * tensorCoeff d e N (tensorPrincipal d e) *
      jointMoment f N s d e (fun _ => 1) (tensorPrincipal d e) =
        (baseAlpha s N : ℂ) *
          ((if d=e then principalMass (f.sample) (f.density N) prod d else 0 : ℝ):ℂ) := by
  rw [baseTensorCoeff_principal hs, tensor_principal_coeff]
  by_cases h : d=e
  · subst e
    simp only [ite_true, mul_one]
    unfold jointMoment principalMass
    rw [Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [← toCharacter_eval hs, toCharacter_principal,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hunit i hi)),
      mul_one, tensor_principal_eval hd hd, union_self]
    split_ifs <;> simp
  · simp [h]

theorem joint_nonprincipal_bound {s d e : Finset ℕ} {U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N)
    (hunit : ∀ i ∈ f.sample, (prod i).Coprime (level s))
    (H : ℝ) (hH : 0 ≤ H)
    (hfreq : ∀ ψ : LocalFamily s,
      (∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
        ‖jointMoment f N s d e ψ χ‖) ≤ H) :
    |jointGram f N s d e - (if d=e then principalOrdered f N d else 0)| ≤
      (2^s.card*singleWeight d e*H)/((N:ℝ)/6) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let α := baseAlpha s N
  let X := (N:ℝ)/6
  have hX : 0 < X := by dsimp [X]; positivity
  let principal : LocalFamily s := fun _ => 1
  let entry (ψ : LocalFamily s) (χ : Family d e) :=
    baseTensorCoeff s N ψ * tensorCoeff d e N χ * jointMoment f N s d e ψ χ
  have h := joint_gram_expansion f N hN hs hd he hα hunit
  change ((((α*X*jointGram f N s d e):ℝ):ℂ)) =
    ∑ ψ : LocalFamily s, ∑ χ : Family d e, entry ψ χ at h
  have hsplit : (∑ ψ : LocalFamily s, ∑ χ : Family d e, entry ψ χ) =
      entry principal (tensorPrincipal d e) +
      ∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
    have hinner (ψ : LocalFamily s) :
        (∑ χ : Family d e, entry ψ χ) =
          (if ψ=principal then entry principal (tensorPrincipal d e) else 0) +
          ∑ χ ∈ univ.filter (fun χ : Family d e =>
            ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
      by_cases hψ : ψ=principal
      · subst ψ
        simp only [ite_true, ne_eq, not_true_eq_false, false_or]
        have hf : (univ.filter (fun χ : Family d e => ¬ χ = tensorPrincipal d e)) =
            univ.erase (tensorPrincipal d e) := by
          ext χ
          simp
        rw [hf, add_sum_erase _ _ (mem_univ _)]
      · simp [hψ]
    rw [sum_congr rfl (fun ψ _ => hinner ψ), sum_add_distrib]
    simp
  rw [hsplit] at h
  have hp := joint_principal_value f N hs hd he hunit
  change entry principal (tensorPrincipal d e) = _ at hp
  rw [hp] at h
  have hscale : α * X * (if d=e then principalOrdered f N d else 0) =
      α*(if d=e then principalMass (f.sample) (f.density N) prod d else 0) := by
    unfold principalOrdered X
    split_ifs
    · field_simp
    · ring
  have hrem : (((α*X*(jointGram f N s d e -
       (if d=e then principalOrdered f N d else 0)) : ℝ):ℂ)) =
      ∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
    rw [mul_sub, hscale, Complex.ofReal_sub, Complex.ofReal_mul α, h]
    ring
  have herr : ‖(∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ : ℂ)‖ ≤
      2^s.card*α*singleWeight d e*H := by
    refine (norm_sum_le _ _).trans ?_
    have hsingle : 0 ≤ singleWeight d e := by
      unfold singleWeight colH
      exact prod_nonneg fun _ _ => by unfold localH; positivity
    have hinner (ψ : LocalFamily s) :
        ‖∑ χ ∈ univ.filter (fun χ : Family d e =>
           ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ‖ ≤
          ‖baseTensorCoeff s N ψ‖*singleWeight d e*H := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ χ ∈ univ.filter (fun χ : Family d e =>
          ψ ≠ principal ∨ χ ≠ tensorPrincipal d e),
            ‖baseTensorCoeff s N ψ‖*singleWeight d e*‖jointMoment f N s d e ψ χ‖ :=
          sum_le_sum (fun χ hχ => by
            unfold entry
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (tensorCoeff_norm hd he χ) (norm_nonneg _)) (norm_nonneg _))
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hfreq ψ) (mul_nonneg (norm_nonneg _) hsingle)
    refine (sum_le_sum fun ψ _ => hinner ψ).trans ?_
    rw [← sum_mul, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (baseTensorCoeff_abs_sum hs N) hsingle) hH
  rw [← hrem, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos hα hX)] at herr
  apply (le_div_iff₀ hX).mpr
  apply le_of_mul_le_mul_left _ hα
  nlinarith only [herr]

end
end Second.Frames.AsymFrame




