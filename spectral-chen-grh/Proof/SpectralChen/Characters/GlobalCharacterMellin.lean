import SpectralChen.Characters.GlobalCharacterRectangle
import SpectralChen.Characters.GlobalCharacterPlancherel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reflection on the critical Mellin line

At fixed height, a three-prime product is a multiplicative convolution.
Its Fourier coefficient is the product of a short transform and the
square of a long transform. The principal character gives the reference
term. Only the long window changes level. The short character sum stays
at the original modulus, including its zeros on nonunits.

`centered_bound` keeps both savings in the nonprincipal space.
`actual_bound` passes to a height-independent majorant for the short sum.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

def mellin (τ : ℝ) (p : ℕ) : ℂ := 1 / (p : ℂ) ^ ((1:ℂ)/2 + Complex.I * τ)

theorem mellin_norm (τ : ℝ) (p : ℕ) : ‖mellin τ p‖ = 1 / Real.sqrt p := by
  have he : ((1:ℂ)/2 + Complex.I * τ).re = 1/2 := by norm_num
  rw [mellin,norm_div,norm_one,Complex.norm_natCast_cpow_of_re_ne_zero p
    (by rw [he]; norm_num),he,Real.sqrt_eq_rpow]

theorem mellin_second_moment {s : Finset ℕ} {n D : ℕ} [NeZero n]
    (hn : Odd n) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D) (τ : ℝ) :
    (∑ χ : DirichletCharacter ℂ n, ‖twist s (mellin τ) χ‖ ^ 2) /
      (n.totient : ℝ) ≤ mass s + spacing s D / n :=
  second_moment_mean hn hs hd (fun p _ => (mellin_norm τ p).le)

namespace Rectangle

variable (X : Rectangle) {N n D : ℕ}

def main (n : ℕ) : ℂ :=
  (∑ r ∈ X.long, X.v r) ^ 2 * (∑ p ∈ X.short with p.Coprime n, X.u p) /
    (n.totient : ℂ)

theorem principal_wave (hN : N.Coprime n) (hl : ∀ p ∈ X.long, p.Coprime n) :
    X.wave N (1 : DirichletCharacter ℂ n) =
      (∑ r ∈ X.long, X.v r) ^ 2 * (∑ p ∈ X.short with p.Coprime n, X.u p) := by
  have hp (p : ℕ) (h : p.Coprime n) : (1 : DirichletCharacter ℂ n) p = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime p n).mpr h)
  have hr : twist X.long X.v (1 : DirichletCharacter ℂ n) = ∑ r ∈ X.long, X.v r := by
    refine sum_congr rfl fun p h => ?_
    rw [hp p (hl p h),mul_one]
  rw [wave,hp _ hN,map_one,one_mul,hr,sum_filter]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  split
  · next h => rw [hp p h,mul_one]
  · next h =>
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p n).mp h),mul_zero]

/-- The reflected coefficient after removal of the constant mode.
The frequency count and the energy both exclude the principal character. -/
theorem centered_bound [NeZero n] (hN : N.Coprime n)
    (hl : ∀ p ∈ X.long, p.Coprime n)
    {V : ℝ} (hV : ∀ f ∈ n.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    ‖X.original N n - X.main n‖ ≤
      Real.sqrt ((1 - 1 / (n.totient : ℝ)) * centeredEnergy X.short X.u n) * V ^ 2 := by
  have ht : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have identity : (n.totient : ℂ) * (X.original N n - X.main n) =
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ n), X.wave N χ := by
    have hu : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    rw [mul_sub, ← X.orthogonality hN, main, mul_div_cancel₀ _ hu, ← X.principal_wave hN hl,
      ← add_sum_erase _ (X.wave N) (mem_univ 1), add_sub_cancel_left]
  have long_bound (χ : DirichletCharacter ℂ n) (hχ : χ ≠ 1) : ‖twist X.long X.v χ‖ ≤ V := by
    have hc : χ.conductor ∈ n.divisors.erase 1 :=
      mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
        Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
    have he := twist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hl X.v
    rw [changeLevel_primitiveCharacter] at he
    rw [he]
    exact hV _ hc _ (mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)
  apply le_of_mul_le_mul_left _ ht
  rw [← Complex.norm_natCast (n.totient), ← norm_mul, identity, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nonprincipal_mean _ _) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun χ hχ => ?_
  rw [wave, norm_mul, norm_mul, norm_pow, Complex.norm_conj, mul_comm ‖twist X.short X.u χ‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (long_bound χ (mem_erase.mp hχ).1) 2)

/-- The phase-independent bound integrated on the Mellin line.
Both the loss of the principal frequency and the energy removed by its
projection are nonnegative, so the same numerical envelope applies. -/
theorem actual_bound [NeZero n] (hn : Odd n) (hN : N.Coprime n)
    (hl : ∀ p ∈ X.long, p.Coprime n) (hs : ∀ p ∈ X.short, Odd p)
    (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    {V : ℝ} (_hv : 0 ≤ V)
    (hV : ∀ f ∈ n.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    ‖X.original N n - X.main n‖ ≤
      Real.sqrt (mass X.short + spacing X.short D / n) * V ^ 2 := by
  refine (X.centered_bound hN hl hV).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (sq_nonneg _))
  exact (mul_le_of_le_one_left (centeredEnergy_nonneg _ _)
    (sub_le_self _ (by positivity))).trans (centeredEnergy_le hn hs hd hw)

theorem actual_sum_bound {T : Finset ℕ} (hn : ∀ n ∈ T, Odd n) (hN : ∀ n ∈ T, N.Coprime n)
    (hl : ∀ n ∈ T, ∀ p ∈ X.long, p.Coprime n) (hs : ∀ p ∈ X.short, Odd p)
    (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    (a : ℕ → ℂ) (V : ℕ → ℝ) (hv : ∀ n ∈ T, 0 ≤ V n)
    (hV : ∀ n ∈ T, ∀ f ∈ n.divisors.erase 1,
      ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V n) :
    ‖(∑ n ∈ T, a n * X.original N n) - ∑ n ∈ T, a n * X.main n‖ ≤
      ∑ n ∈ T, ‖a n‖ * (Real.sqrt (mass X.short + spacing X.short D / n) * V n ^ 2) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n h => ?_)
  have : NeZero n := ⟨by obtain ⟨k,hk⟩ := hn n h; omega⟩
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (X.actual_bound (hn n h) (hN n h) (hl n h) hs hd hw (hv n h) (hV n h)) (norm_nonneg _)

end Rectangle
end SpectralChen.Intervals.Fourier
