import SpectralChen.Prime.GlobalWindowProgression

/-! Orthogonality after passage to primitive representatives.
This section averages over all characters of a fixed modulus. -/

noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset DirichletCharacter
open scoped Classical

attribute [local instance] complex_roots
variable {N d n : ℕ} [NeZero d]

theorem primitive_mul_apply (χ ψ : DirichletCharacter ℂ d)
    (hx : n.Coprime χ.conductor) (hy : n.Coprime ψ.conductor) :
    (χ * ψ).primitiveCharacter n = χ.primitiveCharacter n * ψ.primitiveCharacter n := by
  have h := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
  have hl : n.Coprime (Nat.lcm χ.conductor ψ.conductor) :=
    (hx.mul_right hy).of_dvd_right (Nat.lcm_dvd_mul _ _)
  have h₁ : changeLevel h (χ.primitiveCharacter.mul ψ.primitiveCharacter) = χ*ψ := by
    rw [DirichletCharacter.mul,MonoidHom.map_mul,← changeLevel_trans,← changeLevel_trans,
      changeLevel_primitiveCharacter,changeLevel_primitiveCharacter]
  have h₂ := primitiveCharacter_changeLevel_apply h
    (χ.primitiveCharacter.mul ψ.primitiveCharacter) (n:ℤ)
  rw [h₁, primitiveCharacter_apply_of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hl)] at h₂
  rw [DirichletCharacter.mul,MulChar.mul_apply,
    changeLevel_eq_cast_of_dvd' _ _ (Nat.isCoprime_iff_coprime.mpr hl),
    changeLevel_eq_cast_of_dvd' _ _ (Nat.isCoprime_iff_coprime.mpr hl)] at h₂
  simpa using h₂

omit [NeZero d] in
theorem primitive_zero_iff (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ.primitiveCharacter n = 0 ↔ ¬ n.Coprime χ.conductor := by
  rw [← Int.cast_natCast, apply_eq_zero_iff, Nat.isCoprime_iff_coprime]

theorem primitive_translate (χ ψ : DirichletCharacter ℂ d)
    (hx : χ.primitiveCharacter n ≠ 0) :
    (χ * ψ).primitiveCharacter n = χ.primitiveCharacter n * ψ.primitiveCharacter n := by
  have hx' : n.Coprime χ.conductor := by simpa [primitive_zero_iff] using hx
  by_cases hy : n.Coprime ψ.conductor
  · exact primitive_mul_apply χ ψ hx' hy
  · have hxy : ¬ n.Coprime (χ * ψ).conductor := by
      intro he
      have h0 : χ ∈ subgroupOfCoprimeConductor n := hx'
      have h1 : χ*ψ ∈ subgroupOfCoprimeConductor n := he
      have h2 := (subgroupOfCoprimeConductor (R := ℂ) (n := d) n).mul_mem
        ((subgroupOfCoprimeConductor (R := ℂ) (n := d) n).inv_mem h0) h1
      exact hy (by simpa using h2)
    rw [(primitive_zero_iff ψ n).mpr hy, (primitive_zero_iff _ n).mpr hxy, mul_zero]

/-- At a fixed integer the primitive evaluations vanish outside a subgroup.
On that subgroup they form a character. -/
theorem primitive_nonneg (d n : ℕ) [NeZero d] :
    0 ≤ ∑ χ : DirichletCharacter ℂ d, (χ.primitiveCharacter n).re := by
  by_cases hs : ∀ χ : DirichletCharacter ℂ d, χ.primitiveCharacter n = 0 ∨
      χ.primitiveCharacter n = 1
  · exact sum_nonneg fun χ _ => by rcases hs χ with h|h <;> simp [h]
  push Not at hs
  obtain ⟨ψ,hψ,h1⟩ := hs
  have he : (∑ χ : DirichletCharacter ℂ d, χ.primitiveCharacter n) = 0 := by
    refine eq_zero_of_mul_eq_self_left h1 ?_
    rw [mul_sum]
    simp_rw [← primitive_translate ψ _ hψ]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective ψ)
      (fun χ => (ψ*χ).primitiveCharacter n) (fun χ => χ.primitiveCharacter n) (fun _ => rfl)
  rw [← Complex.re_sum, he]
  simp

def logCoefficient (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.exp (2.43*Real.log n)

/-- The real part of the absolutely convergent Euler product derivative. -/
def EulerSeries (s : Family N d) : Prop :=
  ∀ χ : DirichletCharacter ℂ d, HasSum (fun n : ℕ =>
    logCoefficient n * (χ.primitiveCharacter n).re) (-(s χ).D)

theorem EulerSeries.sum_nonpos {s : Family N d} (h : EulerSeries s) :
    (∑ χ : DirichletCharacter ℂ d, (s χ).D) ≤ 0 := by
  have hs := hasSum_sum (s := univ)
    (f := fun (χ : DirichletCharacter ℂ d) (n : ℕ) =>
      logCoefficient n * (χ.primitiveCharacter n).re)
    (a := fun χ => -(s χ).D) (fun χ _ => h χ)
  rw [sum_neg_distrib] at hs
  apply neg_nonneg.mp
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  rw [← mul_sum]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.exp_pos _).le) (primitive_nonneg _ n)

omit [NeZero d] in
theorem arch_parity {f : ℕ} {χ : DirichletCharacter ℂ f} (s : Spectrum N f χ) :
    s.A ≤ -0.5635 - 0.1165*(χ (-1)).re := by
  rcases χ.even_or_odd with he | ho
  · have he' : χ (-1) = 1 := he
    apply s.parity.trans
    rw [ite_eq_left he,he']
    norm_num
  · have ho' : χ (-1) = -1 := ho
    apply s.parity.trans
    rw [ite_eq_right ho.not_even,ho']
    norm_num

omit [NeZero d] in
theorem primitive_neg (χ : DirichletCharacter ℂ d) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa using χ.primitiveCharacter_apply_of_isCoprime (a := -1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))

omit [NeZero d] in
theorem neg_ne (hd : 2 < d) : (-1 : ZMod d) ≠ 1 := by
  intro he
  have he' : ((2 : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp he
  have h := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 d).mp he')
  omega

theorem sum_parity (hd : 2 < d) :
    (∑ χ : DirichletCharacter ℂ d, (χ.primitiveCharacter (-1)).re) = 0 := by
  simp_rw [primitive_neg]
  rw [← Complex.re_sum,sum_characters_eq_zero ℂ (neg_ne hd)]
  simp

theorem sum_delta (d : ℕ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, delta χ.conductor) = 1 := by
  simp only [delta, ← eq_one_iff_conductor_eq_one]
  simp

theorem Family.arch_sum (hd : 2 < d) (s : Family N d) :
    (∑ χ, (s χ).A) ≤ -0.5635 * d.totient := by
  have ha := sum_le_sum (s := univ) fun χ _ => arch_parity (s χ)
  rw [sum_sub_distrib, ← mul_sum, sum_parity hd, sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_zero,sub_zero,mul_comm] at ha
  exact ha

section Average

variable {ι : Type} [Fintype ι] {f : ι → ℕ}
    {ξ : ∀ i, DirichletCharacter ℂ (f i)}

/-- This version permits a fixed small twist. Its hypotheses are on the
sum of logarithmic derivatives and the combined gamma terms, before any
absolute values are taken on those quantities. -/
theorem average_bound (s : ∀ i, Spectrum N (f i) (ξ i)) (L : ℝ)
    (T : ι → ℂ)
    (hcount : 58 ≤ Fintype.card ι)
    (hlevel : ∀ i, Real.log (f i) ≤ L)
    (hA : (∑ i, (s i).A) ≤ -0.5635 * Fintype.card ι)
    (hD : (∑ i, (s i).D) ≤ 0.012 * Fintype.card ι)
    (hδ : (∑ i, delta (f i)) ≤ 1)
    (hchange : ∀ i, ‖T i - Q N (ξ i)‖ + residual N (f i) ≤ 0.001 * Real.sqrt N) :
    (∑ i, ‖T i - centerTerm N (f i)‖) ≤
      (Fintype.card ι : ℝ) * (Real.sqrt N * (eta * L - 0.27)) := by
  have hn : (58 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcount
  have h1 : ∀ i, 1.93 * (s i).leading ≤
      L/2 + (s i).A + (s i).D + delta (f i)*(1/2.43 + 1/1.43) := by
    intro i
    rw [Spectrum.leading,mul_div_cancel₀ _ (by norm_num : (1.93:ℝ) ≠ 0)]
    linarith only [hlevel i]
  have h2 := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, sum_const,card_univ,nsmul_eq_mul] at h2
  have h3 : (∑ i, (s i).leading) ≤
      (Fintype.card ι : ℝ)*(eta*L - 0.271) := by
    unfold eta
    norm_num at h2 hA hD ⊢
    linarith only [h2,hA,hD,hδ,hn]
  have hp : ∀ i, ‖T i - centerTerm N (f i)‖ ≤
      0.001 * Real.sqrt N + Real.sqrt N * (s i).leading := by
    intro i
    have ht := dist_triangle (T i) (Q N (ξ i)) (centerTerm N (f i))
    simp only [dist_eq_norm] at ht
    linarith only [ht,(s i).direct,hchange i]
  apply (sum_le_sum (s := univ) (fun i _ => hp i)).trans
  rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (N:ℝ))]

end Average

theorem ap_average (hc : N.Coprime d) (hd : 2 < d) (hφ : 58 ≤ d.totient)
    (w : ℕ → ℝ) (s : Family N d) (hs : EulerSeries s)
    (hw : changeCost N d w + residual N d ≤ 0.001 * Real.sqrt N) :
    |ap N d w - main N ∅ / d.totient| ≤
      Real.sqrt N * (eta * Real.log d - 0.27) := by
  have hlog (χ : DirichletCharacter ℂ d) : Real.log χ.conductor ≤ Real.log d := by
    apply Real.log_le_log
    · exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    · exact_mod_cast Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have ha := average_bound s (Real.log d) (transform (d := d) N w)
    (by rwa [char_card]) hlog (by rw [char_card]; exact s.arch_sum hd)
    (hs.sum_nonpos.trans (by positivity)) (sum_delta d).le (fun χ =>
      le_trans (add_le_add (correction_le N w χ)
        (add_le_add_right (div_le_div_of_nonneg_right
          (add_le_add_left (hlog χ) _) (Real.sqrt_nonneg _)) _)) hw)
  rw [char_card, mul_comm] at ha
  exact (ap_error hc w).trans ((div_le_iff₀
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d) : (0:ℝ) < d.totient)).mpr ha)

end SpectralChen.Intervals.Rows.Quadratic

#print axioms SpectralChen.Intervals.Rows.Quadratic.ap_average
#print axioms SpectralChen.Intervals.Rows.Quadratic.plan_start
