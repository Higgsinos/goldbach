import Second.Frames.MellinSource
import SpectralChen.Samples.GlobalLocalTwist

/-! For a fixed small-base character the short variable is estimated at the
actual column modulus, with the base character incorporated into its
complex weights. Every nonprincipal pair is retained. -/

open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows.Quadratic.Local
open DirichletCharacter

variable (c : Cell) {k d N : ℕ}

def shortTwisted (ψ : DirichletCharacter ℂ k) (τ : ℝ) (n : ℕ) : ℂ :=
  SpectralChen.Intervals.Fourier.mellin τ n * ψ n

def longTwisted (ψ : DirichletCharacter ℂ k) (τ : ℝ) (n : ℕ) : ℂ :=
  c.smooth τ n * ψ n

theorem tensor_eval (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (n : ℕ) : tensor ψ χ n = ψ n * χ n := by
  by_cases hn : n.Coprime (k*d)
  · rw [tensor, MulChar.mul_apply, Rectangle.changeLevel_unit _ _ hn,
      Rectangle.changeLevel_unit _ _ hn]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)]
    by_cases hk : n.Coprime k
    · have hd : ¬ n.Coprime d := fun h => hn (Nat.coprime_mul_iff_right.mpr ⟨hk,h⟩)
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hd), mul_zero]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hk), zero_mul]

theorem nonprincipal_pair [NeZero k] [NeZero d] (hkd : k.Coprime d)
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (h : ψ ≠ 1 ∨ χ ≠ 1) : tensor ψ χ ≠ 1 := by
  rcases h with hψ|hχ
  · exact tensor_ne_one hkd hψ χ
  · by_cases hψ : ψ=1
    · subst ψ
      unfold tensor
      simpa [changeLevel_eq_one_iff] using hχ
    · exact tensor_ne_one hkd hψ χ

theorem twisted_integrand (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (N : ℕ) (τ : ℝ) :
    complexIntegrand c N (fun n => ψ n * χ n) τ =
      twist (c.short N) (shortTwisted ψ τ) χ *
      (twist c.long (longTwisted c ψ τ) χ)^2 * c.transform N τ := by
  simp_rw [← tensor_eval ψ χ]
  rw [complexIntegrand_char]
  have he (s : Finset ℕ) (u : ℕ → ℂ) :
      twist s u (tensor ψ χ) = twist s (fun n => u n * ψ n) χ := by
    unfold twist
    apply sum_congr rfl
    intro n hn
    rw [tensor_eval]
    ring
  rw [he, he]
  rfl

theorem twisted_long_bound [NeZero k] [NeZero d] [NeZero (k*d)]
    (hc : k.Coprime d) (hl : ∀ r ∈ c.long, r.Coprime (k*d))
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (hχ : ψ ≠ 1 ∨ χ ≠ 1) (τ : ℝ) {K : ℝ}
    (ht : ∀ f ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖twist c.long (longTwisted c ψ τ) χ‖ ≤ K := by
  have he : twist c.long (longTwisted c ψ τ) χ =
      twist c.long (c.smooth τ) (tensor ψ χ) := by
    unfold twist longTwisted
    apply sum_congr rfl
    intro n hn
    rw [tensor_eval]
    ring
  rw [he]
  exact nonprincipal_long c hl (nonprincipal_pair hc ψ χ hχ) τ ht

theorem twisted_height_abs_sum [NeZero k] [NeZero d] [NeZero (k*d)]
    (hc : k.Coprime d) (hz : 2 ≤ c.z) (hd : Odd d)
    (hl : ∀ r ∈ c.long, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexIntegrand c N (fun n => ψ n * χ n) τ‖) ≤
      (d.totient:ℝ)*c.cost N d*(K^2*‖c.transform N τ‖) := by
  let C := univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1)
  have hn (χ : DirichletCharacter ℂ d) (hχ : χ ∈ C) :
      ‖complexIntegrand c N (fun n => ψ n * χ n) τ‖ ≤
      ‖twist (c.short N) (shortTwisted ψ τ) χ‖*(K^2*‖c.transform N τ‖) := by
    rw [twisted_integrand, norm_mul, norm_mul, norm_pow, mul_assoc]
    gcongr
    exact twisted_long_bound c hc hl ψ χ (mem_filter.mp hχ).2 τ ht
  refine (sum_le_sum hn).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hw (p : ℕ) (_ : p ∈ c.short N) : ‖shortTwisted ψ τ p‖ ≤ 1/√(p:ℝ) := by
    rw [shortTwisted, norm_mul, SpectralChen.Intervals.Fourier.mellin_norm]
    exact mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)
  have h := subset_bound hd (c.short_odd hz N) (c.short_le N) hw C
  refine h.trans ?_
  have hC : (C.card:ℝ) ≤ d.totient := by
    have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast (card_le_univ _).trans_eq hcard
  rw [cost]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α:=ℝ) d.totient)]

theorem twisted_integrated_abs_sum [NeZero k] [NeZero d] [NeZero (k*d)]
    (hN : 0 < N) (hc : k.Coprime d) (hz : 2 ≤ c.z) (hd : Odd d)
    (hl : ∀ r ∈ c.long, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexMass c N (fun n => ψ n * χ n)‖) ≤
      c.b/4 * (d.totient:ℝ) * c.cost N d * c.energy N K := by
  let C := univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1)
  have hconst : 0 ≤ c.b/4 * (1/(2*π)) := by
    have hb := c.bpos
    positivity
  have hh (χ : DirichletCharacter ℂ d) (_ : χ ∈ C) :
      ‖complexMass c N (fun n => ψ n * χ n)‖ ≤ c.b/4 * (1/(2*π)) *
        ∫ τ, ‖complexIntegrand c N (fun n => ψ n * χ n) τ‖ := by
    rw [complex_mellin c hN, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := c.bpos; positivity), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤ (1/(2*π):ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
      (by have := c.bpos; positivity)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum, ← integral_finsetSum C (fun χ _ =>
    (complex_integrable c hN (fun n => ψ n * χ n)).norm)]
  have hmajor := hi.const_mul ((d.totient:ℝ)*c.cost N d)
  have hfi : Integrable (fun τ => ∑ χ ∈ C, ‖complexIntegrand c N (fun n => ψ n * χ n) τ‖) :=
    integrable_finsetSum C (fun χ _ => (complex_integrable c hN (fun n => ψ n * χ n)).norm)
  have hu := integral_mono hfi hmajor
    (fun τ => twisted_height_abs_sum c hc hz hd hl ψ τ (hk τ) (ht τ))
  rw [integral_const_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu hconst).trans_eq ?_
  unfold Cell.energy
  ring

theorem twisted_T8_T9 [NeZero k] [NeZero d] [NeZero (k*d)]
    (hN : 0 < N) (hc : k.Coprime d) (hz : 2 ≤ c.z) (hd : Odd d)
    (hl : ∀ r ∈ c.long, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 (k*d) J B₁) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexMass c N (fun n => ψ n * χ n)‖) ≤
      c.b/4 * (d.totient:ℝ) * c.cost N d *
        (√(N:ℝ)*Moment.price (B₁+J*log ((k*d:ℕ):ℝ)) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg (k*d)))
  have h := Moment.T8 hC hj
  have he := c.kernel_energy hN (Moment.major_continuous _ _) h.1
  have hl' : ∀ τ, ∀ f ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ ((k*d:ℕ):ℝ))
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [mul_le_mul_of_nonneg_left hlog hj]
  refine (twisted_integrated_abs_sum c hN hc hz hd hl ψ (Moment.major_pos hC hj) hl' he.1).trans ?_
  have hb := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

end
end Second.Frames

