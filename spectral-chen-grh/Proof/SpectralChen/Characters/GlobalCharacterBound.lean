import SpectralChen.Characters.GlobalCharacterCoefficient
import SpectralChen.Characters.GlobalCharacterMellin

/-!
# The signed conductor bound for finite truncations

The absolute value is applied after forming every conductor coefficient.
The first-prime estimate is unconditional and the long-variable input
is a pointwise upper bound on the primitive window at the same frequency.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {f Q D N : ℕ}

def weight (Q : ℕ) (T : Finset ℕ) (k f : ℕ) : ℝ :=
  if (f.primeFactors ∩ T).card ≤ k then
    (∏ p ∈ (Q.primeFactors \ f.primeFactors) \ T, (1 - 1 / ((p : ℝ) - 1))) *
      ‖truncated localWeight ((Q.primeFactors \ f.primeFactors) ∩ T)
        (k-(f.primeFactors ∩ T).card)‖ else 0

private lemma local_norm {p : ℕ} (hp : p.Prime) :
    ((p-1:ℕ) : ℝ) * ‖localWeight p‖ = 1 ∧
    ‖1 + localWeight p‖ = 1 - 1 / ((p:ℝ) - 1) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 1 ≤ (p:ℝ)-1 := by linarith
  have h₀ : 0 < (p:ℝ)-1 := by linarith
  have hg : 0 ≤ 1 - 1 / ((p:ℝ)-1) := sub_nonneg.mpr ((div_le_one h₀).mpr h)
  have he : localWeight p = (((-1:ℝ) / ((p:ℝ)-1) : ℝ) : ℂ) := by
    simp [localWeight]
  constructor
  · rw [he,Complex.norm_real,norm_div,norm_neg,norm_one,Real.norm_of_nonneg h₀.le,
      Nat.cast_sub hp.one_le,Nat.cast_one,mul_div_cancel₀ _ h₀.ne']
  · have he' : 1 + localWeight p = ((1 - 1 / ((p:ℝ)-1) : ℝ) : ℂ) := by
      simp [localWeight,neg_div,sub_eq_add_neg]
    rw [he',Complex.norm_of_nonneg hg]

theorem norm_coefficient (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    (f.totient : ℝ) * ‖Rectangle.coefficient Q.divisors (monomial T k) f‖ =
      weight Q T k f := by
  rw [evaluation h hf,weight]
  split
  · rw [norm_mul,norm_mul,norm_prod,norm_prod,← mul_assoc,squarefree_totient
      (h.squarefree_of_dvd hf),Nat.cast_prod,← prod_mul_distrib]
    have he : (∏ p ∈ f.primeFactors, ((p-1:ℕ) : ℝ) * ‖localWeight p‖) = 1 :=
      prod_eq_one fun _ hp => (local_norm (Nat.prime_of_mem_primeFactors hp)).1
    rw [he,one_mul]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    exact (local_norm (Nat.prime_of_mem_primeFactors
      (mem_sdiff.mp (mem_sdiff.mp hp).1).1)).2
  · simp

theorem bound (X : Rectangle) (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q) (T : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (τ : ℝ) (hw : ∀ p ∈ X.short, X.u p = mellin τ p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖(∑ n ∈ Q.divisors, monomial T k n * X.original N n) -
      Rectangle.coefficient Q.divisors (monomial T k) 1 * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1, weight Q T k f * Real.sqrt (survival f) *
        Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  have h := X.grouped_bound hQ ho hN hu
    (fun _ h => Nat.dvd_of_mem_divisors h) (monomial T k) hs hd
    (fun p hp => by rw [hw p hp,mellin_norm]) V hV
  refine h.trans_eq (sum_congr rfl fun f hf => ?_)
  rw [norm_coefficient hQ (Nat.dvd_of_mem_divisors (mem_erase.mp hf).2)]

end SpectralChen.Intervals.Fourier.Signed
