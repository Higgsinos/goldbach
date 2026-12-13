import SpectralChen.FixedDyadic
import SpectralChen.CharacterInterval

/-!
# Signed frequencies at a single modulus

Positive representatives include r/2 when the modulus is even.
Negative representatives stop strictly below that endpoint.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped ComplexConjugate Classical
variable {r : ℕ} [NeZero r]

theorem charCoeff_positive (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      ∑ i ∈ Ico 1 r, χ i * conj (f i) := by
  let _ : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne'
  unfold charCoeff residues
  rw [sum_filter_of_ne (by
    intro a _ h
    by_contra ha
    exact h (by simp [MulChar.map_nonunit χ ha]))]
  have hsub : (∑ a : ZMod r, conj (χ a) * f a) =
      ∑ a : ZMod r with a ≠ 0, conj (χ a) * f a := by
    symm
    apply sum_filter_of_ne
    intro a _ ha h0
    exact ha (by rw [h0, MulChar.map_nonunit χ (by simp)]; simp)
  rw [hsub, map_sum]
  apply sum_bij (fun a _ => a.val)
  · intro a ha
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (mem_filter.mp ha).2,a.val_lt⟩
  · exact fun _ _ _ _ h => ZMod.val_injective _ h
  · intro i hi
    have hi' := mem_Ico.mp hi
    have hv := ZMod.val_natCast_of_lt hi'.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, ZMod.val_pos.mp (by rw [hv]; exact hi'.1)⟩,hv⟩
  · intro a _
    rw [map_mul, starRingEnd_self_apply, ZMod.natCast_zmod_val]

theorem signed_frequencies (hr : 1 < r) (f : ZMod r → ℂ)
    (χ : DirichletCharacter ℂ r) :
    conj (charCoeff f χ) =
      twisted (Ico 1 (r/2+1)) (fun i => conj (f i)) χ +
      χ (-1) * twisted (Ico 1 ((r-1)/2+1)) (fun i => conj (f (-i))) χ := by
  rw [charCoeff_positive hr, ← sum_Ico_consecutive _ (show 1 ≤ r/2+1 by omega)
    (show r/2+1 ≤ r by omega), twisted, twisted, mul_sum]
  congr 1
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · symm
    apply sum_bij (fun i _ => r-i)
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [mem_Ico] at hi hj
      omega
    · intro j hj
      refine ⟨r-j, ?_, ?_⟩ <;> simp only [mem_Ico] at hj ⊢ <;> omega
    · intro i hi
      have hii := mem_Ico.mp hi
      rw [Nat.cast_sub (show i ≤ r by omega), ZMod.natCast_self, zero_sub,
        ← neg_one_mul (i : ZMod r), map_mul]
      ring

theorem interval_frequency_neg (r : ℕ) [NeZero r] (s : Finset ℕ) (x : ZMod r) :
    additiveImage r s (fun _ => 1) (-x) = conj (additiveImage r s (fun _ => 1) x) := by
  simp only [additiveImage, one_mul, mul_neg, AddChar.map_neg_eq_conj, map_sum]

theorem interval_frequency_bound {m n j : ℕ} (hmn : m ≤ n)
    (hj : j ∈ Ico 1 (r/2+1)) {X : ℝ} (hX : ((n-m:ℕ):ℝ) ≤ X) :
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ X ∧
    ‖additiveImage r (Ico m n) (fun _ => 1) j‖ ≤ (r:ℝ)/j := by
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simpa [ZMod.stdAddChar_apply] using hX
  · have hg := geometric_interval (r:=r) (j:=j) (mem_Ico.mpr ⟨hj₁,by omega⟩) hmn
    rw [geometricCap, min_eq_left (show j ≤ r-j by omega)] at hg
    exact hg.trans (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < j from hj₁)) (by linarith))

theorem fourth_add_bound (a b : ℂ) :
    ‖a+b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have h : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  rw [show ‖a+b‖^4 = (‖a+b‖^2)^2 by ring]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a‖^2-‖b‖^2)])

theorem transformed_fourth (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n) (fun _ => 1)) χ‖^4) ≤
    320*(r:ℝ)^3*X^2*dyadicLoss r := by
  let f := additiveImage r (Ico m n) (fun _ => 1)
  let A := Ico 1 (r/2+1)
  let B := Ico 1 ((r-1)/2+1)
  let p (i : ℕ) := conj (f i)
  let q (i : ℕ) := conj (f (-(i : ZMod r)))
  have hs : A ⊆ Icc 1 r := by
    intro i hi
    simp only [A, mem_Ico, mem_Icc] at hi ⊢
    omega
  have ht : B ⊆ A := by
    intro i hi
    simp only [A, B, mem_Ico] at hi ⊢
    omega
  have hp := four_geometric r A p hX hx hs (by
    intro i hi
    simpa only [p, f, RCLike.norm_conj] using interval_frequency_bound hmn hi hlen)
  have hq := four_geometric r B q hX hx (ht.trans hs) (by
    intro i hi
    simpa only [q, f, interval_frequency_neg, RCLike.norm_conj] using
      interval_frequency_bound hmn (ht hi) hlen)
  calc
    _ ≤ ∑ χ ∈ primitiveChars r, 8*(‖twisted A p χ‖^4 + ‖twisted B q χ‖^4) := by
      refine sum_le_sum fun χ _ => ?_
      rw [← RCLike.norm_conj, signed_frequencies hr]
      refine (fourth_add_bound _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add le_rfl
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) 4
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end SpectralChen.LargeSieve