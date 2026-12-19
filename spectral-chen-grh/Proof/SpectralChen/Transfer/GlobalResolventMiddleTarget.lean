import SpectralChen.Reflection.GlobalOrderedBound

/-! Changing only the residue class of the reflected T8–T9 estimate.
The window, the short-prime support and the normalization stay at N. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d R : ℕ} {D J B₁ : ℝ}

theorem actual_target (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖(c.rectangle N τ).original R d - (c.rectangle N τ).main d‖ ≤ c.cost N d * K^2 := by
  have ho := modulus_odd hd
  have : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  exact (c.rectangle N τ).actual_bound ho hc (c.long_unit hD hY hd) (c.short_odd hz N)
    (c.short_le N) (fun p _ => (Fourier.mellin_norm τ p).le) hk ht

theorem residue_target (N R d : ℕ) (τ : ℝ) :
    c.integrand N (residue R d) τ =
      (c.rectangle N τ).original R d * c.transform N τ := by
  simp only [integrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,wave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring

theorem integrated_target (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    |c.L N (residue R d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * c.energy N K := by
  let F := residue R d - reference d
  have he : c.L N F = c.L N (residue R d) - c.L N (reference d) := by
    simp only [L,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.integrand N F τ =
      ((c.rectangle N τ).original R d - (c.rectangle N τ).main d) * c.transform N τ := by
    rw [sub_mul,← c.residue_target,← c.reference_eq N d τ (c.long_unit hD hY hd)]
    simp only [integrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.integrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖c.transform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual_target hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.L_mellin (c.convergence hn),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold energy
  ring

theorem T8_T9_target (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue R d) - c.L N (reference d)| ≤
      c.b / 4 * c.cost N d * (√(N:ℝ) * Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := c.kernel_energy hn (Moment.major_continuous _ _) h.1
  have hl : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major (B₁+J*log d) J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ d)
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [mul_le_mul_of_nonneg_left hlog hj]
  refine (c.integrated_target hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)


end SpectralChen.Intervals.Rows.Ordered.Cell
#print axioms SpectralChen.Intervals.Rows.Ordered.Cell.T8_T9_target
