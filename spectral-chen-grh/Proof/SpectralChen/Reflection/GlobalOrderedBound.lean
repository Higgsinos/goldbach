import SpectralChen.Reflection.GlobalOrderedMoment

/-! The fixed-modulus estimate for the real sample of (F1). The only
remaining spectral input is (T5) for the long prime sum at conductors
dividing the chosen modulus. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real MeasureTheory SpectralChen.Intervals.Fourier
variable (c : Cell) {N d : ℕ} {D J B₁ : ℝ}

def T5 (d : ℕ) (J B₁ : ℝ) : Prop :=
  ∀ τ : ℝ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
    ‖twist c.long (c.smooth τ) χ‖ ≤ J*log ((f:ℝ)*(4+|τ|)) + B₁

theorem T8_T9 (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue N d) - c.L N (reference d)| ≤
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
  refine (c.integrated hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

theorem F1_modulus (hn : 4 ≤ N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.L N (residue N d) - c.L N (reference d)| / B .first N c.z ≤
      (3*c.b / (2*√(N:ℝ)*V N c.z)) * c.cost N d * Moment.price (B₁+J*log d) J := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine (div_le_div_of_nonneg_right (c.T8_T9 (by omega) hz hD hY hd hc hj hb ht)
    (B_pos hn .first c.z).le).trans_eq ?_
  have hv := V_pos N c.z
  have hs := sqrt_pos.mpr hn'
  rw [B]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
