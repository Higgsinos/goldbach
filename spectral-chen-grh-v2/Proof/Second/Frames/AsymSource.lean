import Second.Frames.AsymFrame

/-! Mellin and Parseval for the ordered rectangle with two different long
windows. Both long sums are estimated on the same combined conductor. -/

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

def complexMass (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ f.sample, (f.density N i : ℂ)*F (prod i)

def multiplier (i : Triple) (F : ℕ → ℂ) : ℂ :=
  (f.g₁ i.2.1 : ℂ)*(f.g₂ i.2.2 : ℂ)*F (prod i)

def integrand (N : ℕ) (F : ℕ → ℂ) (τ : ℝ) : ℂ :=
  ∑ i ∈ f.sample, f.multiplier i F * f.kernel.wave N (prod i) τ

def smooth₁ (τ : ℝ) (n : ℕ) : ℂ := (f.g₁ n : ℂ)*SpectralChen.Intervals.Fourier.mellin τ n

def smooth₂ (τ : ℝ) (n : ℕ) : ℂ := (f.g₂ n : ℂ)*SpectralChen.Intervals.Fourier.mellin τ n

def cost (d Q : ℕ) : ℝ := √(mass f.short + spacing f.short Q/d)

def T5 (d : ℕ) (J B₁ : ℝ) : Prop :=
  ∀ τ, ∀ k ∈ d.divisors.erase 1, ∀ χ ∈ primitives k,
    ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ J*log ((k:ℝ)*(4+|τ|))+B₁ ∧
    ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ J*log ((k:ℝ)*(4+|τ|))+B₁

theorem integrand_integrable (hf : f.primes) {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    Integrable (f.integrand N F) := by
  refine integrable_finsetSum _ (fun i hi => ?_)
  exact (f.kernel.wave_integrable (f.kernel.convergence hN) (f.sample_prod_pos hf hi)).const_mul _

theorem inversion (hf : f.primes) {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    f.complexMass N F = ((f.a*f.kernel.b:ℝ):ℂ) *
      ((1/(2*π):ℝ) • ∫ τ, f.integrand N F τ) := by
  unfold complexMass integrand
  rw [integral_finsetSum _ (fun i hi => (f.kernel.wave_integrable (f.kernel.convergence hN)
      (f.sample_prod_pos hf hi)).const_mul (f.multiplier i F)), smul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← mul_smul_comm, f.kernel.inversion (f.kernel.convergence hN)
    (f.sample_prod_pos hf hi)]
  unfold density multiplier
  push_cast
  ring

theorem integrand_twisted {N k d : ℕ} (ψ : DirichletCharacter ℂ k)
    (χ : DirichletCharacter ℂ d) (τ : ℝ) :
    f.integrand N (fun n => ψ n * χ n) τ =
      twist f.short (shortTwisted ψ τ) χ *
      twist f.long₁ (fun n => f.smooth₁ τ n * ψ n) χ *
      twist f.long₂ (fun n => f.smooth₂ τ n * ψ n) χ * f.kernel.transform N τ := by
  unfold integrand multiplier
  simp only [sample, sum_product, twist, sum_mul, mul_sum]
  try simp_rw [sum_comm (s := f.long₁) (t := f.short)]
  try simp_rw [sum_comm (s := f.long₂) (t := f.short)]
  try simp_rw [sum_comm (s := f.long₂) (t := f.long₁)]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp only [prod, wave, smooth₁, smooth₂, shortTwisted, mellin_mul, Nat.cast_mul, map_mul]
  ring

theorem long_bound {k d : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hc : k.Coprime d) (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (hχ : ψ ≠ 1 ∨ χ ≠ 1) (s : Finset ℕ) (v : ℕ → ℂ)
    (hu : ∀ n ∈ s, n.Coprime (k*d)) {K : ℝ}
    (ht : ∀ r ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives r,
      ‖twist s v χ‖ ≤ K) : ‖twist s (fun n => v n * ψ n) χ‖ ≤ K := by
  let ρ := tensor ψ χ
  have hρ : ρ ≠ 1 := nonprincipal_pair hc ψ χ hχ
  have he : twist s (fun n => v n * ψ n) χ = twist s v ρ := by
    unfold twist ρ
    apply sum_congr rfl
    intro n hn
    rw [tensor_eval]
    ring
  rw [he]
  have hcond : ρ.conductor ∈ (k*d).divisors.erase 1 :=
    mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hρ,
      Nat.mem_divisors.mpr ⟨ρ.conductor_dvd_level,NeZero.ne _⟩⟩
  have he := Rectangle.twist_changeLevel ρ.conductor_dvd_level ρ.primitiveCharacter hu v
  rw [changeLevel_primitiveCharacter] at he
  rw [he]
  exact ht _ hcond _ (mem_filter.mpr ⟨mem_univ _, ρ.primitiveCharacter_isPrimitive⟩)

theorem height_abs_sum {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (hl₁ : ∀ r ∈ f.long₁, r.Coprime (k*d))
    (hl₂ : ∀ r ∈ f.long₂, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ r ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives r,
      ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ K ∧ ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ K) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖f.integrand N (fun n => ψ n * χ n) τ‖) ≤
      (d.totient:ℝ)*f.cost d Q*(K^2*‖f.kernel.transform N τ‖) := by
  let C := univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1)
  have hn (χ : DirichletCharacter ℂ d) (hχ : χ ∈ C) :
      ‖f.integrand N (fun n => ψ n * χ n) τ‖ ≤
      ‖twist f.short (shortTwisted ψ τ) χ‖*(K^2*‖f.kernel.transform N τ‖) := by
    rw [f.integrand_twisted, norm_mul, norm_mul, norm_mul]
    have ha := long_bound hc ψ χ (mem_filter.mp hχ).2 f.long₁ (f.smooth₁ τ) hl₁
      (fun r hr χ hχ => (ht r hr χ hχ).1)
    have hb := long_bound hc ψ χ (mem_filter.mp hχ).2 f.long₂ (f.smooth₂ τ) hl₂
      (fun r hr χ hχ => (ht r hr χ hχ).2)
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

theorem integrated_abs_sum {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hf : f.primes) (ha : 0 ≤ f.a) (hN : 0 < N) (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (hl₁ : ∀ r ∈ f.long₁, r.Coprime (k*d))
    (hl₂ : ∀ r ∈ f.long₂, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ r ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives r,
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
    (fun τ => f.height_abs_sum hc hd hs hQ hl₁ hl₂ ψ τ (hk τ) (ht τ))
  rw [integral_const_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu hconst).trans_eq ?_
  unfold Cell.energy
  ring

theorem T8_T9 {N k d Q : ℕ} [NeZero k] [NeZero d] [NeZero (k*d)]
    (hf : f.primes) (ha : 0 ≤ f.a) (hN : 0 < N) (hc : k.Coprime d) (hd : Odd d)
    (hs : ∀ q ∈ f.short, Odd q) (hQ : ∀ q ∈ f.short, q ≤ Q)
    (hl₁ : ∀ r ∈ f.long₁, r.Coprime (k*d))
    (hl₂ : ∀ r ∈ f.long₂, r.Coprime (k*d)) (ψ : DirichletCharacter ℂ k)
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : f.T5 (k*d) J B₁) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ d => ψ ≠ 1 ∨ χ ≠ 1),
      ‖f.complexMass N (fun n => ψ n * χ n)‖) ≤
      f.a*f.kernel.b * (d.totient:ℝ) * f.cost d Q *
        (√(N:ℝ)*Moment.price (B₁+J*log ((k*d:ℕ):ℝ)) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg (k*d)))
  have h := Moment.T8 hC hj
  have he := f.kernel.kernel_energy hN (Moment.major_continuous _ _) h.1
  have hl' : ∀ τ, ∀ r ∈ (k*d).divisors.erase 1, ∀ χ ∈ primitives r,
      ‖twist f.long₁ (f.smooth₁ τ) χ‖ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ ∧
      ‖twist f.long₂ (f.smooth₂ τ) χ‖ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ := by
    intro τ r hr χ hχ
    have hfd := Finset.mem_erase.mp hr
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (r:ℝ) ≤ ((k*d:ℕ):ℝ))
    have hupper : J*log ((r:ℝ)*(4+|τ|))+B₁ ≤ Moment.major (B₁+J*log ((k*d:ℕ):ℝ)) J τ := by
      rw [log_mul hf0.ne' (by positivity), Moment.major]
      linarith only [mul_le_mul_of_nonneg_left hlog hj]
    exact ⟨(ht τ r hr χ hχ).1.trans hupper, (ht τ r hr χ hχ).2.trans hupper⟩
  refine (f.integrated_abs_sum hf ha hN hc hd hs hQ hl₁ hl₂ ψ
    (Moment.major_pos hC hj) hl' he.1).trans ?_
  have hb := f.kernel.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

end
end Second.Frames.AsymFrame



