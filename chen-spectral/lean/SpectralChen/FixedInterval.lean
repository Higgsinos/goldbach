import SpectralChen.FixedFrequency
import SpectralChen.CharacterInduced

/-!
# The primitive fourth moment of an interval

The short case follows from the polynomial bound. In the long case
Gauss inversion transfers the fourth moment to the two signed collections
of geometric sums. Möbius inversion then imposes coprimality with a
separate integer N, without changing the modulus.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
variable {r : ℕ} [NeZero r]

theorem four_long (hr : 1 < r) {m n : ℕ} (hmn : m ≤ n)
    {X : ℝ} (hX : 0 < X) (hx : (r:ℝ) ≤ X^2) (hlen : ((n-m:ℕ):ℝ) ≤ X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ico m n, χ i‖^4) ≤
    320*(r:ℝ)*X^2*dyadicLoss r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^2 by positivity)
  calc
    _ = ∑ χ ∈ primitiveChars r, ‖charCoeff (additiveImage r (Ico m n)
        (fun _ => 1)) χ‖^4 := by
      rw [sum_mul]
      refine sum_congr rfl fun χ hχ => ?_
      have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
      rw [primitive_transform hp, norm_mul, mul_pow, show 4 = 2*2 by rfl,
        pow_mul ‖gaussSum χ⁻¹ ZMod.stdAddChar‖, gauss_norm_sq hp.inv]
      simp [twisted]
    _ ≤ _ := (transformed_fourth hr hmn hX hx hlen).trans_eq (by ring)

theorem four_short (hr : 1 < r) {X : ℕ} (hX : 0 < X) (hx : (X:ℝ)^2 ≤ r)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ s, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  have hb := fourpoly r s (fun _ => 1) hs (A:=1) (by simp)
  simp only [twisted, one_mul, one_pow, mul_one] at hb
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hlog : (1+log ((X:ℝ)^2))^4 ≤ dyadicLoss r := by
    have hn : 0 ≤ log ((X:ℝ)^2) := log_nonneg (one_le_pow₀ hx')
    unfold dyadicLoss frequencyLoss
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
    have hle : (X:ℝ)^2 ≤ (2*r:ℝ)^2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right (log_le_log (by positivity) hle) _) 4
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith :
    (r:ℝ)+X^2 ≤ 320*r) (sq_nonneg _)) hlog (by positivity) (by positivity))

theorem four_interval (hr : 1 < r) {m n X : ℕ} (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n, χ i‖^4) ≤
    320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r := by
  rcases le_total ((X:ℝ)^2) r with h|h
  · exact four_short hr hX h _ (by intro i hi; simp only [mem_Ioc, mem_Icc] at hi ⊢; omega)
  · have he : Ioc m n = Ico (m+1) (n+1) := by ext i; simp only [mem_Ioc,mem_Ico]; omega
    rw [he]
    exact four_long hr (by omega) (by positivity) h (by norm_cast; omega)

omit [NeZero r] in
theorem coprime_interval_eq (χ : DirichletCharacter ℂ r) {N : ℕ} (hN : N ≠ 0) (m n : ℕ) :
    (∑ i ∈ Ioc m n with i.Coprime N, χ i) =
      ∑ d ∈ N.divisors, (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ N.divisors, if d ∣ i then (μ d : ℂ) * χ i else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← sum_mul, coprime_sum hN i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, ← mul_sum, sum_on_multiples χ (Nat.pos_of_mem_divisors hd)]

/-- Primitive fourth moment with the ambient coprimality restriction. -/
theorem fourint (hr : 1 < r) {N : ℕ} (hN : N ≠ 0) {m n X : ℕ}
    (hmn : m ≤ n) (hn : n ≤ X) (hX : 0 < X) :
    (∑ χ ∈ primitiveChars r, ‖∑ i ∈ Ioc m n with i.Coprime N, χ i‖^4) ≤
    tau N ^ 4 * (320*(r:ℝ)*(X:ℝ)^2*dyadicLoss r) := by
  simp_rw [coprime_interval_eq _ hN]
  refine fourth_blocks N.divisors (primitiveChars r)
    (fun d χ => (μ d : ℂ) * (χ d * ∑ j ∈ Ioc (m/d) (n/d), χ j)) ?_
  intro d _
  refine le_trans ?_ (four_interval hr (Nat.div_le_div_right hmn : m/d ≤ n/d)
    ((Nat.div_le_self n d).trans hn) hX)
  refine sum_le_sum fun χ _ => ?_
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
  rw [norm_mul, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (by positivity) hμ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))) 4

end SpectralChen.LargeSieve