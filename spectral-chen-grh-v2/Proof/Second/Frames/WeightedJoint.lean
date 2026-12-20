import Second.Frames.JointGram

/-! The absolute nonprincipal Gram contribution with the actual base
weights kept inside the character sum. This form can be used before
combining complete character blocks at different moduli. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell

variable (c : Cell) (N : ℕ)

def majorLocal (p : ℕ) (χ : DirichletCharacter ℂ p) : ℝ :=
  1/((p:ℝ)-2)+(if χ=1 then ((p:ℝ)-3)/((p:ℝ)-2) else 0)

def majorBase (s : Finset ℕ) (ψ : LocalFamily s) : ℝ :=
  ∏ p : s, majorLocal p.val (ψ p)

theorem majorLocal_nonneg {p : ℕ} (hp : 3≤p) (χ : DirichletCharacter ℂ p) :
    0≤majorLocal p χ := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  unfold majorLocal
  have h₁ : 0≤1/((p:ℝ)-2) := div_nonneg (by norm_num) (by linarith)
  have h₂ : 0≤((p:ℝ)-3)/((p:ℝ)-2) := div_nonneg (by linarith) (by linarith)
  split_ifs <;> linarith

theorem baseCoeff_major {p : ℕ} [Fact p.Prime] (hp : 3≤p)
    (a : ZMod p) (χ : DirichletCharacter ℂ p) :
    ‖baseCoeff p a χ‖≤maskAlpha p a*majorLocal p χ := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  by_cases hχ : χ=1
  · subst χ
    rw [baseCoeff_principal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (maskAlpha_nonneg (by omega) a)]
    have he : majorLocal p 1=1 := by
      unfold majorLocal
      simp only [ite_true]
      field_simp [show (p:ℝ)-2≠0 by linarith]
      ring
    rw [he,mul_one]
  · by_cases ha : IsUnit a
    · rw [baseCoeff,ite_eq_left ha,ite_eq_right hχ,zero_sub,norm_neg,norm_div,
        character_norm_unit p χ _ ha.inv,maskAlpha,ite_eq_left ha,majorLocal,ite_eq_right hχ,add_zero]
      rw [← Complex.ofReal_natCast,show (1:ℂ)=((1:ℝ):ℂ) by norm_num,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      apply le_of_eq
      field_simp [show (p:ℝ)-2≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
      ring
    · simp only [baseCoeff,ite_eq_right ha,ite_eq_right hχ,norm_zero,maskAlpha,one_mul]
      exact majorLocal_nonneg hp χ

theorem baseTensor_major {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (h3 : ∀ p∈s,3≤p)
    (ψ : LocalFamily s) : ‖baseTensorCoeff s N ψ‖≤baseAlpha s N*majorBase s ψ := by
  unfold baseTensorCoeff baseAlpha majorBase
  rw [norm_prod,←prod_coe_sort s (fun p=>maskAlpha p N),←prod_mul_distrib]
  apply prod_le_prod₀
  · intro p hp; exact norm_nonneg _
  · intro p hp
    letI : Fact p.val.Prime := ⟨hs p.val p.property⟩
    exact baseCoeff_major (h3 p.val p.property) (N : ZMod p.val) (ψ p)

theorem joint_nonprincipal_weighted {s d e : Finset ℕ} {U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N)
    (hunit : ∀ i ∈ c.sample N, (prod i).Coprime (level s))
    (h3 : ∀ p∈s,3≤p) :
    |jointGram c N s d e - (if d=e then principalOrdered c N d else 0)| ≤
      singleWeight d e/((N:ℝ)/6) *
        ∑ ψ : LocalFamily s, majorBase s ψ *
          ∑ χ ∈ univ.filter (fun χ : Family d e =>
            ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
            ‖jointMoment c N s d e ψ χ‖ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let α := baseAlpha s N
  let X := (N:ℝ)/6
  have hX : 0 < X := by dsimp [X]; positivity
  let principal : LocalFamily s := fun _ => 1
  let entry (ψ : LocalFamily s) (χ : Family d e) :=
    baseTensorCoeff s N ψ * tensorCoeff d e N χ * jointMoment c N s d e ψ χ
  have h := joint_gram_expansion c N hN hs hd he hα hunit
  change ((((α*X*jointGram c N s d e):ℝ):ℂ)) =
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
  have hp := joint_principal_value c N hs hd he hunit
  change entry principal (tensorPrincipal d e) = _ at hp
  rw [hp] at h
  have hscale : α * X * (if d=e then principalOrdered c N d else 0) =
      α*(if d=e then principalMass (c.sample N) (c.density N) prod d else 0) := by
    unfold principalOrdered X
    split_ifs
    · field_simp
    · ring
  have hrem : (((α*X*(jointGram c N s d e -
       (if d=e then principalOrdered c N d else 0)) : ℝ):ℂ)) =
      ∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
    rw [mul_sub, hscale, Complex.ofReal_sub, Complex.ofReal_mul α, h]
    ring
  have hsweight : 0≤singleWeight d e := by
    unfold singleWeight colH
    exact prod_nonneg fun _ _ => by unfold localH; positivity
  have herr : ‖(∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ : ℂ)‖ ≤
      α*singleWeight d e*(∑ ψ : LocalFamily s, majorBase s ψ *
        ∑ χ ∈ univ.filter (fun χ : Family d e =>
          ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), ‖jointMoment c N s d e ψ χ‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro ψ hψ
    refine (norm_sum_le _ _).trans ?_
    rw [←mul_assoc,mul_sum]
    apply sum_le_sum
    intro χ hχ
    unfold entry
    rw [norm_mul,norm_mul]
    have h1 := baseTensor_major N hs h3 ψ
    have h2 := tensorCoeff_norm hd he χ
    have h3' : 0≤majorBase s ψ := by
      unfold majorBase
      exact prod_nonneg fun p hp=>majorLocal_nonneg (h3 p.val p.property) (ψ p)
    have h := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hα.le h3')
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)
  rw [←hrem,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hα hX)] at herr
  apply le_of_mul_le_mul_left _ (mul_pos hα hX)
  convert herr using 1 <;> field_simp [hX.ne'] <;> ring

end
end Second.Frames

