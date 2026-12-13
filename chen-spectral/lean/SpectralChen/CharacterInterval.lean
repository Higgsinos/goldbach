import SpectralChen.CharacterConductor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Field.GeomSum

/-!
# Primitive character sums on an interval

The additive Fourier expansion has no constant term. An explicit
geometric progression bound and reflection of the residues give a
uniform bound independent of the length of the interval.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Real Finset
open scoped ComplexConjugate
variable {r : ℕ} [NeZero r]

theorem chord_bound {j : ℕ} (hj : j < r) :
    (4:ℝ) * (min j (r-j) : ℕ) / r ≤ ‖ZMod.stdAddChar (j : ZMod r) - 1‖ := by
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj.le
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hc := ZMod.stdAddChar_coe (N := r) (j:ℤ)
  push_cast at hc
  rw [hc, show 2 * (π:ℂ) * Complex.I * (j:ℂ) / r =
     Complex.I * ((2 * π * j / r : ℝ) : ℂ) by push_cast; ring,
     Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [Nat.cast_min, Nat.cast_sub hj.le]
  rcases le_total (j:ℝ) (r-j) with h | h
  · rw [min_eq_left h]
    have hs := Real.le_sin_mul (x := 2 * j / r) (by positivity)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * j / r) = 2 * π * j / r / 2 by ring] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)
  · rw [min_eq_right h]
    have hs := Real.le_sin_mul (x := 2 * (r - j) / r)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hj')) hr.le)
      ((div_le_one hr).mpr (by linarith))
    rw [show π / 2 * (2 * (r - j) / r) = π - 2 * π * j / r / 2 by
      field_simp, Real.sin_pi_sub] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by ring)

def geometricCap (r j : ℕ) : ℝ := (r:ℝ) / (2 * (min j (r-j) : ℕ))

theorem geometric_interval {j : ℕ} (hj : j ∈ Ico 1 r) {m n : ℕ} (hmn : m ≤ n) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ geometricCap r j := by
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  let z := ZMod.stdAddChar (j : ZMod r)
  have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
  have hmin : 0 < min j (r-j) := by omega
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hm : (0:ℝ) < (min j (r-j) : ℕ) := by exact_mod_cast hmin
  simp only [additiveImage, one_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hb : ‖∑ i ∈ Ico m n, z^i‖ * (4 * (min j (r-j) : ℕ) / r) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (chord_bound hj₁) (norm_nonneg _)) ?_
    change ‖∑ i ∈ Ico m n, z^i‖ * ‖z-1‖ ≤ _
    rw [← norm_mul, geom_sum_Ico_mul _ hmn]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hz]
    norm_num
  unfold geometricCap
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_div_assoc, div_le_iff₀ hr] at hb
  change ‖∑ i ∈ Ico m n, z^i‖ * _ ≤ _
  linarith

theorem sum_geometricCap (r : ℕ) :
    ∑ j ∈ Ico 1 r, geometricCap r j ≤ (r:ℝ) * (1 + log r) := by
  have hi : ∑ j ∈ Ico 1 r, ((r-j : ℕ):ℝ)⁻¹ = ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
    apply sum_bij (fun i _ => r-i)
    · intro i h; simp only [mem_Ico] at h ⊢; omega
    · intro i h j k he; simp only [mem_Ico] at h k; omega
    · intro i h
      refine ⟨r-i, ?_, ?_⟩ <;> simp only [mem_Ico] at h ⊢ <;> omega
    · exact fun _ _ => rfl
  have hh : ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ ≤ 1 + log r := by
    have h := harmonic_le_one_add_log r
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun _ _ _ => by positivity)) h
  calc
    _ ≤ ∑ j ∈ Ico 1 r, (r:ℝ)/2 * ((j:ℝ)⁻¹ + ((r-j : ℕ):ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      unfold geometricCap
      rw [← div_div, div_eq_mul_inv _ ((min _ _ : ℕ) : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases min_choice j (r-j) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = (r:ℝ) * ∑ j ∈ Ico 1 r, (j:ℝ)⁻¹ := by
      rw [← mul_sum, sum_add_distrib, hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

/-- The geometric progression estimate before summing the harmonic tail. -/
theorem primitive_interval_geometric {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, χ i‖ * √(r:ℝ) ≤ ∑ j ∈ Ico 1 r, geometricCap r j := by
  have hr : r ≠ 1 := fun e => hne (DirichletCharacter.level_one' χ e)
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr
  have hg : √(r:ℝ) = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
    rw [← gauss_norm_sq hχ.inv, Real.sqrt_sq (norm_nonneg _)]
  have ht : (∑ i ∈ Ico m n, χ i) = twisted (Ico m n) (fun _ => 1) χ := by
    simp [twisted]
  rw [hg, ht, ← norm_mul, ← primitive_transform hχ, charCoeff]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum_of_injOn ZMod.val (ZMod.val_injective r).injOn
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have hu := (mem_filter.mp ha).2
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩
  · intro a ha
    have hu := (mem_filter.mp ha).2
    have he := geometric_interval (r := r) (j := a.val)
      (mem_Ico.mpr ⟨ZMod.val_pos.mpr hu.ne_zero, a.val_lt⟩) hmn
    rw [ZMod.natCast_zmod_val] at he
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans he
  · intro j _ _; unfold geometricCap; positivity

/-- An interval of arbitrary length, with no dependence on its endpoints. -/
theorem primitive_interval {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, χ i‖ ≤ √(r:ℝ) * (1 + log r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  rcases le_total m n with h | h
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rw [mul_right_comm (√(r:ℝ)), Real.mul_self_sqrt hr.le]
    exact (primitive_interval_geometric hχ hne h).trans (sum_geometricCap r)
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    have hl : 0 ≤ log r := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
    positivity

end SpectralChen.LargeSieve
