import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Ring

/-!
# The prime coordinate

We use Dirichlet convolution of arithmetic functions, with the actual
Möbius and von Mangoldt functions. The estimate for proper prime powers
uses only their decomposition by exponent and the trivial counting bound.
-/

noncomputable section
namespace SpectralChen.Vaughan
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

def short (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

def long (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if u < n then f n else 0, by simp⟩

@[simp] theorem short_apply (u n : ℕ) (f : ArithmeticFunction ℝ) :
    short u f n = if n ≤ u then f n else 0 := rfl

@[simp] theorem long_apply (u n : ℕ) (f : ArithmeticFunction ℝ) :
    long u f n = if u < n then f n else 0 := rfl

theorem split (u : ℕ) (f : ArithmeticFunction ℝ) : short u f + long u f = f := by
  ext n
  by_cases h : n ≤ u <;> simp [h, ← not_le]

theorem vaughan (u : ℕ) :
    Λ = short u Λ + short u μ * log - short u μ * short u Λ * zeta +
      long u Λ * (long u μ * zeta) := by
  have hμ : (μ : ArithmeticFunction ℝ) * zeta = 1 := by
    rw [mul_comm, coe_zeta_mul_coe_moebius]
  have hμ' : long u μ = (μ : ArithmeticFunction ℝ) - short u μ :=
    eq_sub_of_add_eq' (split u μ)
  have hΛ : long u Λ = Λ - short u Λ := eq_sub_of_add_eq' (split u Λ)
  rw [hμ', sub_mul, hμ, hΛ, ← vonMangoldt_mul_zeta]
  ring

theorem short_product_zero {n u : ℕ} (hn : u ^ 2 < n) (f g : ArithmeticFunction ℝ) :
    (short u f * short u g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have h : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : a ≤ u
  · have hb : ¬ b ≤ u := fun hb => by
      have := Nat.mul_le_mul ha hb
      rw [h, ← sq] at this
      exact hn.not_ge this
    simp [hb]
  · simp [ha]

theorem long_product_zero {u n : ℕ} (hn : n ≤ u) (f g : ArithmeticFunction ℝ) :
    (long u f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  obtain ⟨he, hn'⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have ha : a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') ⟨b, he.symm⟩
  simp [not_lt.mpr (ha.trans hn)]

theorem abs_long_moebius_zeta (u n : ℕ) :
    |(long u μ * zeta) n| ≤ (n.divisors.card : ℝ) := by
  rw [coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [long_apply]
      split_ifs
      · change |((μ i : ℤ) : ℝ)| ≤ 1
        exact_mod_cast (abs_moebius_le_one (n := i))
      · simp
    _ = _ := by simp

/-- A trivial bound on each prime slice. -/
theorem theta_trivial {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 1 ≤ x) :
    Chebyshev.theta y ≤ y * Real.log x := by
  unfold Chebyshev.theta
  calc
    _ ≤ ∑ i ∈ Ioc 0 ⌊y⌋₊ with Nat.Prime i, Real.log x := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Real.log_le_log (by exact_mod_cast h.1)
        ((Nat.cast_le.mpr h.2).trans ((Nat.floor_le hy).trans hyx))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
      refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
      simpa using Nat.floor_le hy

/-- Count the proper prime powers by their exponents, without a prime number theorem. -/
theorem proper_powers {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      (Real.log x / Real.log 2) * (Real.sqrt x * Real.log x) := by
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
  have hx' : 1 ≤ x := by linarith
  have hlog := Real.log_nonneg hx'
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ ≤ ∑ _ ∈ Icc 2 ⌊Real.log x / Real.log 2⌋₊, Real.sqrt x * Real.log x := by
      apply sum_le_sum
      intro i hi
      have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hpow : x ^ ((1 : ℝ) / i) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx' (one_div_le_one_div_of_le (by norm_num) hi')
      have hs : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨hx₀, by nlinarith⟩)
      exact (theta_trivial (Real.rpow_nonneg hx₀ _) (hpow.trans hs) hx').trans
        (mul_le_mul_of_nonneg_right hpow hlog)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr (show ⌊Real.log x / Real.log 2⌋₊ + 1 - 2 ≤
        ⌊Real.log x / Real.log 2⌋₊ by omega)).trans (Nat.floor_le (by positivity))

/-- Removing prime powers from any interval costs at most the same
quantity, uniformly in the character and in the interval. -/
theorem twisted_prime_error {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 2 ≤ x) {s : Finset ℕ} (hs : s ⊆ Ioc 0 ⌊x⌋₊) :
    ‖(∑ n ∈ s, (Λ n : ℂ) * χ n) -
       ∑ p ∈ s with Nat.Prime p, (Real.log p : ℂ) * χ p‖ ≤
      (Real.log x / Real.log 2) * (Real.sqrt x * Real.log x) := by
  refine le_trans ?_ (proper_powers hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    ← sum_filter_add_sum_filter_not s Nat.Prime (fun n => (Λ n : ℂ) * χ n)]
  have he : (∑ p ∈ s with p.Prime, (Λ p : ℂ) * χ p) =
      ∑ p ∈ s with p.Prime, (Real.log p : ℂ) * χ p := by
    exact sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [he, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun n => ¬n.Prime) hs)
    (fun _ _ _ => vonMangoldt_nonneg))
  apply sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)

end SpectralChen.Vaughan
