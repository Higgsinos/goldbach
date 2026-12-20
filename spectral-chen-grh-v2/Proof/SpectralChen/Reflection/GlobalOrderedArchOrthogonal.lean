import SpectralChen.Reflection.GlobalOrderedArchGamma
/-! Averaging before taking absolute values of the logarithmic derivatives. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Finset Real Local DirichletCharacter
open scoped Classical
attribute [local instance] complex_roots
variable {m d n : ℕ} [NeZero m] [NeZero d]

def induced (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d) :=
  (tensor ψ χ).primitiveCharacter

theorem at_neg (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d) :
    induced ψ χ (-1) = ψ (-1) * χ (-1) := by
  rw [induced,primitive_neg,tensor,MulChar.mul_apply]
  have h₁ := changeLevel_eq_cast_of_dvd' ψ (dvd_mul_right m d)
    (a:=-1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))
  have h₂ := changeLevel_eq_cast_of_dvd' χ (dvd_mul_left d m)
    (a:=-1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))
  simpa using congrArg₂ (· * ·) h₁ h₂

theorem at_small (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ d)
    (hn : n.Coprime m) : induced ψ χ n = ψ n * χ.primitiveCharacter n := by
  have h := primitiveCharacter_changeLevel_apply (dvd_mul_right m d) ψ (n:ℤ)
  have h' := primitiveCharacter_changeLevel_apply (dvd_mul_left d m) χ (n:ℤ)
  simp only [Int.cast_natCast] at h h'
  have hx := ψ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)
  simp only [Int.cast_natCast] at hx
  have hzero : (changeLevel (dvd_mul_right m d) ψ).primitiveCharacter n ≠ 0 := by
    rw [h,hx]
    simpa using (apply_ne_zero_iff ψ (n:ℤ)).mpr (Nat.isCoprime_iff_coprime.mpr hn)
  rw [induced,tensor,primitive_translate _ _ hzero,h,h',hx]

theorem cancel (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hn : n ∈ small) (hc : n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ n).re) = 0 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have he : (n:ZMod m) ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),← Nat.cast_one (R:=ZMod m),
      ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  simp_rw [at_small _ _ hc]
  rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ he,zero_mul,Complex.zero_re]

theorem saving_sum (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hc : ∀ n ∈ small, n.Coprime m) :
    0.292*m.totient ≤ ∑ ψ : DirichletCharacter ℂ m, saving (induced ψ χ) := by
  unfold saving
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_right small_lower (Nat.cast_nonneg _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum,sum_add_distrib,cancel χ hm hn (hc n hn),sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_one,add_zero]

theorem fee_sum (χ : DirichletCharacter ℂ d) (hm : 13 ≤ m)
    (hc : ∀ n ∈ small, n.Coprime m) :
    (∑ ψ : DirichletCharacter ℂ m, fee (induced ψ χ)) ≤ -0.5305*m.totient := by
  have he : (∑ ψ : DirichletCharacter ℂ m, (induced ψ χ (-1)).re) = 0 := by
    simp_rw [at_neg]
    rw [← Complex.re_sum,← sum_mul,sum_characters_eq_zero ℂ (neg_ne (by omega : 2 < m)),
      zero_mul,Complex.zero_re]
  unfold fee
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    sum_const,sum_const,card_univ,char_card,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [saving_sum χ hm hc]

end SpectralChen.Intervals.Rows.Quadratic.Mark
