import SpectralChen.MellinGrowth
import SpectralChen.MellinDecay

/-! # Pairwise domination with the residue factor left outside -/
noncomputable section
namespace SpectralChen.Mellin
open Filter

lemma split_powers (x : ℝ) (hx : 0 < x) :
    x^(1/8:ℝ)*x^(1/8:ℝ) = x^(-(3/4:ℝ))*x := by
  rw [← Real.rpow_add hx,← Real.rpow_add_one hx.ne']
  norm_num

theorem weighted_zeta {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
      ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ) ≤ C * envelope (s,t) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg'⟩ := hg.bound
  obtain ⟨D,hD,ht⟩ := ratio_vertical
  refine ⟨D*(A*B),by positivity,?_⟩
  filter_upwards [ht] with N hn
  intro s t
  have hp := height_pos s t
  apply le_of_mul_le_mul_right _ hp
  rw [norm_mul,norm_mul]
  calc
    _ = ‖f s‖*‖g t‖*(‖LZ N s t‖*height s t)*height s t^(1/8:ℝ) := by ring
    _ ≤ ‖f s‖*‖g t‖*(D*height s t^(1/8:ℝ)*(‖line s‖^2 * ‖line t‖^2))*
          height s t^(1/8:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn s t)
        (by positivity)) (by positivity)
    _ = D*((‖f s‖*‖line s‖^2)*(‖g t‖*‖line t‖^2))*
          (height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by ring
    _ ≤ D*(A*B)*(height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by
      gcongr
      · exact hf' s
      · exact hg' t
    _ = _ := by rw [split_powers _ hp,← mul_assoc]; rfl

lemma forced_growth : ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ r : ℕ, Squarefree r → r.Coprime N →
    ∀ s t : ℝ, ‖forcedResidue N r (shift N s) (shift N t)‖ ≤
      (residueCost * Real.sqrt smallPrimeConstant) * height s t^(1/8:ℝ) := by
  filter_upwards [single_growth,eventually_gt_atTop 1] with N hh hn
  intro he r hr hc s t
  have hs := (shift_pos hn s).le
  have ht := (shift_pos hn t).le
  have h := forced_norm he hr hc hs ht
  have h₀ : 0 ≤ smallPrimeConstant := by
    unfold smallPrimeConstant
    exact Finset.prod_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr.ne_zero
  have h' := h.trans (Real.sqrt_le_sqrt (div_le_self h₀ hr'))
  have hp := (hh s t).1
  have hk : (Kernel.single (shift N s) (shift N t)).Valid := ⟨hs,ht⟩
  rw [forcedResidue,norm_mul,norm_mul,residueCost,mul_right_comm _ (Real.sqrt _),
    mul_right_comm partCost]
  refine mul_le_mul ?_ h' (norm_nonneg _) ?_
  · exact mul_le_mul hp (Kernel.tail_norm hk _) (norm_nonneg _) ((norm_nonneg _).trans hp)
  · exact mul_nonneg ((norm_nonneg _).trans hp) tailConstant_pos.le

end SpectralChen.Mellin
