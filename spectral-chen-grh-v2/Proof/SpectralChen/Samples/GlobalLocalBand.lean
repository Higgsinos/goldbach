import SpectralChen.Samples.GlobalLocalTwist
import SpectralChen.Transfer.GlobalResolventMixed

/-! Principal and nonprincipal coefficients must be combined at each
prime before the triangle inequality is applied. The resulting norm
is 2(1-g), including at the exceptional smallest odd prime. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical
attribute [local instance] complex_roots

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

theorem off_norm {X Y Z : ℂ} {f e : ℝ} (hf : 1 ≤ f)
    (he : Z + X = (f:ℂ) * (X-Y)) (hx : ‖X‖ ≤ e) (hz : ‖Z‖ ≤ (f-1)*e) :
    ‖Y‖ ≤ (2*(1-1/f))*e := by
  have hf' : 0 < f := by linarith only [hf]
  have h : (f:ℂ) * Y = ((f-1:ℝ):ℂ) * X - Z := by
    push_cast
    linear_combination he
  have hu := norm_sub_le (((f-1:ℝ):ℂ) * X) Z
  rw [← h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hf',abs_of_nonneg (sub_nonneg.mpr hf)] at hu
  apply le_of_mul_le_mul_left _ hf'
  have hl : f * (2*(1-1/f)*e) = 2*(f-1)*e := by field_simp
  rw [hl]
  linarith only [hu,hz,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hf)]

theorem Band.exclude [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) (hc : p.Coprime d) (hN : N.Coprime p)
    (hp : p.Prime) :
    Band N d (off N p w) ((1-g p)*M) (2*(1-g p)*ε) := by
  intro χ
  have hf : 1 ≤ (p.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hg : g p = 1/(p.totient:ℝ) := by
    rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hfn : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  rw [hg]
  refine off_norm hf ?_ (h.restrict hw χ) (h.nonprincipal hc χ)
  have ht := modes hw hN χ
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ,ite_eq_left hχ]
    push_cast
    field_simp
    linear_combination ht
  · simpa [hχ] using ht

/-- Support descends even when a particular residue is forced to be a miss. -/
theorem Support.drop (hw : Support N (p*d) w) : Support N d w :=
  fun n hn h => (Nat.coprime_mul_iff_right.mp (hw n hn h)).2

theorem Support.exclude (hw : Support N (p*d) w) : Support N d (off N p w) := by
  intro n hn hh
  exact hw.drop n hn (fun he => hh (by simp [off,he]))

theorem Band.widen (h : Band N d w M ε) {δ : ℝ} (hle : ε ≤ δ) :
    Band N d w M δ := fun χ => (h χ).trans hle

theorem Band.ap_bound [NeZero d] (h : Band N d w M ε) (hc : N.Coprime d) :
    |ap N d w - M / d.totient| ≤ ε := by
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have hi : IsUnit (N : ZMod d)⁻¹ := by
    have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
    have h : IsUnit ((N:ℤ) : ZMod d) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  have he : (((d.totient:ℝ)*ap N d w - M:ℝ):ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        (transform N w χ - if χ = 1 then (M:ℂ) else 0) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sub,
      sum_sub_distrib,sum_orthogonal hc,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
      MulChar.one_apply hi,one_mul]
  apply le_of_mul_le_mul_left _ ht
  conv_lhs => lhs; rw [← abs_of_pos ht]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ ht.ne',← Real.norm_eq_abs,← Complex.norm_real,he]
  have hc' : (d.totient:ℝ)*ε = ∑ _χ : DirichletCharacter ℂ d, ε := by
    rw [sum_const,card_univ,char_card,nsmul_eq_mul]
  rw [hc']
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun χ _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)

#print axioms Band.ap_bound
#print axioms Band.exclude
end SpectralChen.Intervals.Rows.Quadratic.Local
