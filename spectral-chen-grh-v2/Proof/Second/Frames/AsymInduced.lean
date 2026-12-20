import Second.Frames.AsymSource

/-! Direct long estimates at the actual conductor, including loss of a
medium prime when the primitive character is induced. -/
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames.AsymFrame
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows.Quadratic.Local
open DirichletCharacter

variable (f : AsymFrame)

def T5all (d : ℕ) (J B₁ : ℝ) : Prop :=
  ∀ τ, ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
    ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ J*log ((d:ℝ)*(4+|τ|))+B₁ ∧
    ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ J*log ((d:ℝ)*(4+|τ|))+B₁
theorem height_abs_sum_all {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (ψ : DirichletCharacter ℂ k)
    (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ χ : DirichletCharacter ℂ (k*d), χ ≠ 1 →
      ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ K ∧ ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ K) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖f.integrand N (fun n => ψ n * χ n) τ‖) ≤
      (d.totient:ℝ)*f.cost d Q*(K^2*‖f.kernel.transform N τ‖) := by
  let C := univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1)
  have hn (χ : DirichletCharacter ℂ d) (hχ : χ ∈ C) :
      ‖f.integrand N (fun n => ψ n * χ n) τ‖ ≤
      ‖twist f.short (shortTwisted ψ τ) χ‖*(K^2*‖f.kernel.transform N τ‖) := by
    rw [f.integrand_twisted, norm_mul, norm_mul, norm_mul]
    have hnc := nonprincipal_pair hc ψ χ (mem_filter.mp hχ).2
    have htw (s : Finset ℕ) (v : ℕ → ℂ) :
        twist s (fun n => v n * ψ n) χ = twist s v (tensor ψ χ) := by
      unfold twist
      apply sum_congr rfl
      intro n hn
      rw [tensor_eval]
      ring
    have ha := (ht (tensor ψ χ) hnc).1
    have hb := (ht (tensor ψ χ) hnc).2
    rw [htw, htw]
    calc
      _ ≤ ‖twist f.short (shortTwisted ψ τ) χ‖*K*K*‖f.kernel.transform N τ‖ := by
        gcongr
      _ = _ := by ring
  refine (sum_le_sum hn).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hw (p : ℕ) (_ : p ∈ f.short) : ‖shortTwisted ψ τ p‖ ≤ 1/√(p:ℝ) := by
    rw [shortTwisted, norm_mul, SpectralChen.Intervals.Fourier.mellin_norm]
    exact mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)
  have h := subset_bound hd hs hQ hw C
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

theorem integrated_abs_sum_all {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hf : f.primes) (ha : 0 ≤ f.a) (hN : 0 < N) (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (ψ : DirichletCharacter ℂ k)
    {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ χ : DirichletCharacter ℂ (k*d), χ ≠ 1 →
      ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ K τ ∧ ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖f.kernel.transform N τ‖)) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖f.complexMass N (fun n => ψ n * χ n)‖) ≤
      f.a*f.kernel.b * (d.totient:ℝ) * f.cost d Q * f.kernel.energy N K := by
  let C := univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1)
  have hb := f.kernel.bpos
  have hconst : 0 ≤ f.a*f.kernel.b * (1/(2*π)) := by positivity
  have hh (χ : DirichletCharacter ℂ d) (_ : χ ∈ C) :
      ‖f.complexMass N (fun n => ψ n * χ n)‖ ≤ f.a*f.kernel.b * (1/(2*π)) *
        ∫ τ, ‖f.integrand N (fun n => ψ n * χ n) τ‖ := by
    rw [f.inversion hf hN, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤ (1/(2*π):ℝ)), mul_assoc]
    have hineq := mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm (μ := volume) (f.integrand N (fun n => ψ n * χ n))) hconst
    convert hineq using 1 <;> ring
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum, ← integral_finsetSum C (fun χ _ =>
    (f.integrand_integrable hf hN (fun n => ψ n * χ n)).norm)]
  have hmajor := hi.const_mul ((d.totient:ℝ)*f.cost d Q)
  have hfi : Integrable (fun τ => ∑ χ ∈ C, ‖f.integrand N (fun n => ψ n * χ n) τ‖) :=
    integrable_finsetSum C (fun χ _ => (f.integrand_integrable hf hN (fun n => ψ n * χ n)).norm)
  have hu := integral_mono hfi hmajor
    (fun τ => f.height_abs_sum_all hc hd hs hQ ψ τ (hk τ) (ht τ))
  rw [integral_const_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu hconst).trans_eq ?_
  unfold Cell.energy
  ring

theorem T8_T9_all {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hf : f.primes) (ha : 0 ≤ f.a) (hN : 0 < N) (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (ψ : DirichletCharacter ℂ k)
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : f.T5all (k*d) J B₁) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖f.complexMass N (fun n => ψ n * χ n)‖) ≤
      f.a*f.kernel.b * (d.totient:ℝ) * f.cost d Q *
        (√(N:ℝ)*Moment.price (B₁+J*log ((k*d:ℕ):ℝ)) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg (k*d)))
  have h := Moment.T8 hC hj
  have he := f.kernel.kernel_energy hN (Moment.major_continuous _ _) h.1
  have hl' : ∀ τ, ∀ χ : DirichletCharacter ℂ (k*d), χ ≠ 1 →
      ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ ∧
      ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ := by
    intro τ χ hχ
    have hupper : J*log (((k*d:ℕ):ℝ)*(4+|τ|))+B₁ =
        Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ := by
      rw [log_mul (by exact_mod_cast (NeZero.ne (k*d)) : (((k*d:ℕ):ℝ)) ≠ 0) (by positivity), Moment.major]
      ring
    exact hupper ▸ ht τ χ hχ
  refine (f.integrated_abs_sum_all hf ha hN hc hd hs hQ ψ
    (Moment.major_pos hC hj) hl' he.1).trans ?_
  have hb := f.kernel.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

end
end Second.Frames.AsymFrame





