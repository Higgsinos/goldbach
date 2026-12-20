import Second.Frames.GramSpectrum
import SpectralChen.Reflection.GlobalOrderedBound
import SpectralChen.Characters.GlobalCharacterMoment

/-! The source estimate for the full character family: first take absolute
values of each Mellin integral, then use the short-prime Parseval estimate
at its actual modulus. No residue class comparison is used. -/

open scoped BigOperators Classical
open Finset Real MeasureTheory

namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open DirichletCharacter

variable (c : Cell)

def complexMass (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ c.sample N, (c.density N i : ℂ)*F (prod i)

def complexMultiplier (i : Triple) (F : ℕ → ℂ) : ℂ :=
  (c.G (log i.2.1):ℂ)*(c.G (log i.2.2):ℂ)*F (prod i)

def complexIntegrand (N : ℕ) (F : ℕ → ℂ) (τ : ℝ) : ℂ :=
  ∑ i ∈ c.sample N, complexMultiplier c i F * c.wave N (prod i) τ

private theorem row_pos {N : ℕ} {i : Triple} (hi : i ∈ c.sample N) : 0 < prod i := by
  obtain ⟨hq,h'⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp h'
  exact Nat.mul_pos (Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp hr).2.1.pos)
    (mem_filter.mp hs).2.1.pos

theorem complex_integrable {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    Integrable (complexIntegrand c N F) := by
  refine integrable_finsetSum _ (fun i hi => ?_)
  exact (c.wave_integrable (c.convergence hN) (row_pos c hi)).const_mul _

theorem complex_mellin {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    complexMass c N F = ((c.b/4:ℝ):ℂ) *
      ((1/(2*π):ℝ) • ∫ τ, complexIntegrand c N F τ) := by
  unfold complexMass complexIntegrand
  rw [integral_finsetSum _ (fun i hi =>
    (c.wave_integrable (c.convergence hN) (row_pos c hi)).const_mul (complexMultiplier c i F)),
    smul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← mul_smul_comm, c.inversion (c.convergence hN) (row_pos c hi)]
  unfold density complexMultiplier
  push_cast
  ring

theorem complexIntegrand_char {N d : ℕ} (χ : DirichletCharacter ℂ d) (τ : ℝ) :
    complexIntegrand c N (fun n => χ n) τ =
      twist (c.short N) (SpectralChen.Intervals.Fourier.mellin τ) χ *
      (twist c.long (c.smooth τ) χ)^2 * c.transform N τ := by
  unfold complexIntegrand complexMultiplier
  simp only [sample, sum_product, twist, sq, sum_mul, mul_sum]
  simp_rw [sum_comm (s := c.long) (t := c.short N)]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp only [prod, wave, smooth, mellin_mul, Nat.cast_mul, map_mul]
  ring

theorem nonprincipal_long {d : ℕ} [NeZero d] (hl : ∀ r ∈ c.long, r.Coprime d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (τ : ℝ)
    {K : ℝ} (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    ‖twist c.long (c.smooth τ) χ‖ ≤ K := by
  have hc : χ.conductor ∈ d.divisors.erase 1 :=
    mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
  have he := Rectangle.twist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hl (c.smooth τ)
  rw [changeLevel_primitiveCharacter] at he
  rw [he]
  exact ht _ hc _ (mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩)

theorem char_height_abs_sum {N d : ℕ} [NeZero d] (hz : 2 ≤ c.z) (hd : Odd d)
    (hl : ∀ r ∈ c.long, r.Coprime d) (τ : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖complexIntegrand c N (fun n => χ n) τ‖) ≤
      (d.totient:ℝ)*c.cost N d*(K^2*‖c.transform N τ‖) := by
  have hn (χ : DirichletCharacter ℂ d)
      (hχ : χ ∈ univ.erase (1 : DirichletCharacter ℂ d)) :
      ‖complexIntegrand c N (fun n => χ n) τ‖ ≤
      ‖twist (c.short N) (SpectralChen.Intervals.Fourier.mellin τ) χ‖*(K^2*‖c.transform N τ‖) := by
    rw [complexIntegrand_char, norm_mul, norm_mul, norm_pow, mul_assoc]
    gcongr
    exact nonprincipal_long c hl (mem_erase.mp hχ).1 τ ht
  refine (sum_le_sum hn).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := subset_bound hd (c.short_odd hz N) (c.short_le N)
    (fun p hp => (SpectralChen.Intervals.Fourier.mellin_norm τ p).le) (univ.erase (1 : DirichletCharacter ℂ d))
  refine h.trans ?_
  have hc : ((univ.erase (1 : DirichletCharacter ℂ d)).card:ℝ) ≤ d.totient := by
    have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast (card_le_univ _).trans_eq hcard
  rw [cost]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) d.totient)]

theorem char_integrated_abs_sum {N d : ℕ} [NeZero d] (hN : 0 < N)
    (hz : 2 ≤ c.z) (hd : Odd d) (hl : ∀ r ∈ c.long, r.Coprime d)
    {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖)) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖complexMass c N (fun n => χ n)‖) ≤
      c.b/4 * (d.totient:ℝ) * c.cost N d * c.energy N K := by
  let C := univ.erase (1 : DirichletCharacter ℂ d)
  have hconst : 0 ≤ c.b/4 * (1/(2*π)) := by
    have hb := c.bpos
    positivity
  have hh (χ : DirichletCharacter ℂ d) (hχ : χ ∈ C) :
      ‖complexMass c N (fun n => χ n)‖ ≤ c.b/4 * (1/(2*π)) *
        ∫ τ, ‖complexIntegrand c N (fun n => χ n) τ‖ := by
    rw [complex_mellin c hN, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := c.bpos; positivity), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤ (1/(2*π):ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
      (by have := c.bpos; positivity)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum, ← integral_finsetSum C (fun χ _ =>
    (complex_integrable c hN (fun n => χ n)).norm)]
  have hmajor := hi.const_mul ((d.totient:ℝ)*c.cost N d)
  have hfi : Integrable (fun τ => ∑ χ ∈ C, ‖complexIntegrand c N (fun n => χ n) τ‖) :=
    integrable_finsetSum C (fun χ _ => (complex_integrable c hN (fun n => χ n)).norm)
  have hu := integral_mono hfi hmajor (fun τ => char_height_abs_sum c hz hd hl τ (hk τ) (ht τ))
  rw [integral_const_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu hconst).trans_eq ?_
  unfold Cell.energy
  ring

/-- The integrated absolute character sum after the exact principal mode is
removed, in terms of T5, the full Parseval moment T9, and the analytic T8. -/
theorem char_T8_T9 {N d : ℕ} [NeZero d] (hN : 0 < N)
    (hz : 2 ≤ c.z) (hd : Odd d) (hl : ∀ r ∈ c.long, r.Coprime d)
    {J B₁ : ℝ} (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖complexMass c N (fun n => χ n)‖) ≤
      c.b/4 * (d.totient:ℝ) * c.cost N d *
        (√(N:ℝ)*Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := c.kernel_energy hN (Moment.major_continuous _ _) h.1
  have hl' : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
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
  refine (char_integrated_abs_sum c hN hz hd hl (Moment.major_pos hC hj) hl' he.1).trans ?_
  have hb := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _)))
    (by unfold cost; positivity)

end
end Second.Frames



