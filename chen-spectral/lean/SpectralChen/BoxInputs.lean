import SpectralChen.BoxMain

/-!
# Uniform parameters for all the boxes at one integer
-/

noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter LargeSieve SpectralChen.Matrix
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

structure Inputs (N Q : ℕ) (Z W δ B : ℝ) (S : Star N Q) : Prop extends Frame N Z W where
  hq : Q = ⌊Z^40⌋₊
  hb : B ≤ Z
  hd : W^4 ≤ (N:ℝ)^δ
  hs : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 1 < r → r ≤ Q →
    χ.IsPrimitive → ¬selected S r χ → PrimeBound N Z W χ

theorem uniform_inputs (h : SmallInput) {D : ℕ} (hD : 10 ≤ D) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ S : ∀ N, Star N (cutoff (D*40) N), Tendsto (fun N => (S N).r) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop,
      Inputs N (cutoff (D*40) N) ((log N)^D) ((N:ℝ)^(powerIndex δ)) δ B (S N) := by
  obtain ⟨S,ht,hS⟩ := h (D*40) (D*200) _ (power_pos hd)
  refine ⟨S,ht,?_⟩
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_pow₀
    (by omega : D ≠ 0)
  filter_upwards [hS,frame_eventually hd D hD,hl.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with N hn p hb hN
  refine ⟨p,?_,hb,?_,?_⟩
  · rw [cutoff,pow_mul]
  · rw [← rpow_natCast _ 4,← rpow_mul (by positivity)]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    unfold powerIndex
    push_cast
    linarith [min_le_left (δ/2000) Mixed.exponent]
  · intro r _ χ hr hr' hc hne
    have hx := hn r χ hr hr' hc (fun he => hne (Or.inr he))
    unfold PrimeBound
    simpa only [pow_mul] using hx

theorem low_defect (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f)
    (hq : q ∈ moduli N) (hr : r ∈ q.divisors) (hQ : r ≤ Q)
    (χ : DirichletCharacter ℂ r) (hχ : χ ∈ primitiveChars r) :
    ‖defect S f q r χ‖ ≤ 3*N/Z^198 := by
  have hv := p.toFrame
  have hp := (mem_Icc.mp (mem_filter.mp hq).1)
  have hr' := Nat.pos_of_mem_divisors hr
  have hl : q/r ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp.1 (Nat.dvd_of_mem_divisors hr)) hr',
      (Nat.div_le_self _ _).trans hp.2⟩
  let _ : NeZero r := ⟨hr'.ne'⟩
  unfold defect mainTerm phaseSum
  by_cases hs : selected S r χ
  · rw [ite_eq_left hs, ← mul_sub, norm_mul,RCLike.norm_conj]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    refine (omitted_norm hv hl χ hf p.hb p.hd).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
  · rw [ite_eq_right hs,sub_zero,norm_mul,RCLike.norm_conj]
    have ht : 1 < r := by
      have : r ≠ 1 := fun hh => hs (Or.inl hh)
      omega
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (sample_low hv hl χ (p.hs r χ ht hQ (mem_filter.mp hχ).2 hs) hf p.hb p.hd)

end SpectralChen.Boxes