import SpectralChen.BoxHigh

/-!
# The cost of the omitted nonunits

Only the two distinguished primitive coefficients need the full
box without the coprimality restriction on the complementary divisor.
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

variable {N h r : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def omitted (N h : ℕ) (f : ℕ → ℝ) :=
  (center N).filter fun i => ¬ i.Coprime h ∧ f i ≠ 0

theorem omitted_card (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hf : IsBox N δ B f) (hd : W^4 ≤ (N:ℝ)^δ) :
    ((omitted N h f).card:ℝ) ≤ W*(N/W^4) := by
  have hw := p.wpos
  let D := h.divisors.filter fun d : ℕ => W^4 ≤ (d:ℝ)
  let A (d : ℕ) := (Ioc 0 N).filter (d ∣ ·)
  have hs : omitted N h f ⊆ D.biUnion A := by
    intro i hi
    obtain ⟨hm,hc,hv⟩ := mem_filter.mp hi
    obtain ⟨d,hp,hdi,hdh⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hh' := (mem_Icc.mp hh).1
    have hh₁ : d ∈ D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdh,by omega⟩,hd.trans (hf.rough i hm hv d hp hdi)⟩
    obtain ⟨h₁,h₂,_⟩ := mem_center.mp hm
    exact mem_biUnion.mpr ⟨d,hh₁,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₁.le⟩,hdi⟩⟩
  have hc : (D.card:ℝ) ≤ W := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (p.ht h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_biUnion_le))).trans ?_
  rw [Nat.cast_sum]
  refine le_trans (b:=∑ _ ∈ D, (N:ℝ)/W^4) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    unfold A
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hd).2 (by positivity)).trans
      (by exact_mod_cast Nat.div_mul_le_self N d)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem omitted_norm (p : Frame N Z W) (hh : h ∈ Icc 1 N) (χ : DirichletCharacter ℂ r)
    (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : W^4 ≤ (N:ℝ)^δ) :
    ‖sample N h f r χ - sample N 1 f r χ‖ ≤ N/Z^198 := by
  have hw := p.wpos
  have hz := p.zpos
  rw [norm_sub_rev, sample_eq p.npos, sample_eq p.npos]
  have he : (center N).filter (fun i => i.Coprime 1) = center N := by simp
  rw [he, ← sum_filter_add_sum_filter_not (center N) (fun i => i.Coprime h),
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ center N with ¬ i.Coprime h, if f i ≠ 0 then W else 0 := by
      refine sum_le_sum fun i hi => ?_
      by_cases hi' : f i ≠ 0
      · rw [ite_eq_left hi',norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
          (((hf.bounded i (mem_filter.mp hi).1).trans hb).trans p.zw)
      · simp [not_not.mp hi']
    _ ≤ _ := by
      rw [← sum_filter, filter_filter, sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (omitted_card p hh hf hd) hw.le).trans ?_
      calc
        _ = N/W^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (((pow_le_pow_right₀ p.zone (by decide : 198 ≤ 500)).trans p.hw).trans
            (le_self_pow₀ p.wone (by decide)))

end SpectralChen.Boxes