import SpectralChen.Vaughan
import SpectralChen.CharacterInduced
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# The parity function and the two truncated Möbius factors

Here the square indicator counts positive squares. Arithmetic functions
by convention vanish at zero. The conductor argument can therefore use
the parity identity without an endpoint convention for the zero square.
-/

noncomputable section
namespace SpectralChen.Parity
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open SpectralChen.Vaughan

def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem squareIndicator_apply {n : ℕ} (hn : n ≠ 0) :
    squareIndicator n = if IsSquare n then 1 else 0 := by
  simp [squareIndicator, hn]

theorem parity_mul (m n : ℕ) :
    liouville (m*n) = liouville m * liouville n := liouville_apply_mul m n

theorem square_of_coprime {m n : ℕ} (h : m.Coprime n) (hs : IsSquare (m*n)) :
    IsSquare m := by
  obtain ⟨k,hk⟩ := hs
  have hu : IsUnit (GCDMonoid.gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hu (show m*n = k^2 by rwa [sq])
  exact ⟨a, by rwa [← sq]⟩

theorem squareIndicator_mul : IsMultiplicative squareIndicator := by
  refine ⟨by simp [squareIndicator], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have he : IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
    exact ⟨fun hs => ⟨square_of_coprime h hs, square_of_coprime h.symm (mul_comm m n ▸ hs)⟩,
      fun ⟨ha,hb⟩ => ha.mul hb⟩
  simp only [squareIndicator_apply (mul_ne_zero hm hn), squareIndicator_apply hm,
    squareIndicator_apply hn, he]
  split_ifs <;> simp_all

theorem square_power {p k : ℕ} (hp : p.Prime) : IsSquare (p^k) ↔ Even k := by
  constructor
  · intro hs
    simpa only [Nat.factorization_pow_self hp] using
      (Nat.isSquare_iff_even_factorization.mp hs p hp)
  · rintro ⟨j, rfl⟩
    exact ⟨p^j, pow_add p j j⟩

theorem alternating (k : ℕ) :
    ∑ j ∈ range (k+1), (-1:ℤ)^j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.even_add_one]
    rcases Nat.even_or_odd k with h | h
    · simp [h, pow_succ, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]

theorem liouville_zeta : liouville * zeta = squareIndicator := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [squareIndicator, liouville_apply_one]
  | prime_pow p k hp _ =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
      alternating, square_power hp]
  | coprime a b _ _ hab ha hb =>
    rw [IsMultiplicative.map_mul_of_coprime _ hab, ha, hb,
      squareIndicator_mul.map_mul_of_coprime hab]
    exact isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem liouville_eq_moebius_square : liouville = μ * squareIndicator := by
  rw [← liouville_zeta, mul_left_comm, moebius_mul_coe_zeta, mul_one]

theorem moebius_split (u : ℕ) :
    (μ : ArithmeticFunction ℝ) =
    2 * short u μ - short u μ * short u μ * zeta + long u μ * long u μ * zeta := by
  have he : long u μ = (μ : ArithmeticFunction ℝ) - short u μ :=
    eq_sub_of_add_eq' (Vaughan.split u μ)
  have hi : (μ : ArithmeticFunction ℝ) * zeta = 1 := coe_moebius_mul_coe_zeta
  rw [he]
  calc
    _ = 2 * short u μ - 2 * short u μ * ((μ : ArithmeticFunction ℝ) * zeta)
        + (μ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) * zeta) := by simp [hi]
    _ = _ := by ring

theorem liouville_sum (n : ℕ) :
    liouville n = ∑ x ∈ n.divisorsAntidiagonal with IsSquare x.2, μ x.1 := by
  rw [liouville_eq_moebius_square, ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply sum_congr rfl
  intro x hx
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h2 : x.2 ≠ 0 := fun h => hn (by rw [← he, h, mul_zero])
  rw [squareIndicator_apply h2, mul_ite, mul_one, mul_zero]

theorem liouville_split (u : ℕ) :
    (liouville : ArithmeticFunction ℝ) =
    (2 * short u μ - short u μ * short u μ * zeta + long u μ * long u μ * zeta) *
      (squareIndicator : ArithmeticFunction ℝ) := by
  rw [← moebius_split, liouville_eq_moebius_square, intCoe_mul]

open SpectralChen.LargeSieve DirichletCharacter
variable {q r l : ℕ}

theorem parity_multiples (ξ : DirichletCharacter ℂ r) {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    (∑ i ∈ Ioc m n with d ∣ i, (liouville i : ℂ) * ξ i) =
      ((liouville d : ℂ) * ξ d) * ∑ j ∈ Ioc (m/d) (n/d), (liouville j : ℂ) * ξ j := by
  rw [Finset.mul_sum]
  symm
  apply sum_bij (fun j _ => j*d)
  · intro j hj
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hm,
      (Nat.le_div_iff_mul_le hd).mp hn⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    obtain ⟨hm,hn⟩ := mem_Ioc.mp hi
    refine ⟨i/d, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_, Nat.div_le_div_right hn⟩,
      Nat.div_mul_cancel hdi⟩
    rwa [Nat.div_mul_cancel hdi]
  · intro j _
    rw [liouville_apply_mul, Int.cast_mul, Nat.cast_mul, map_mul]
    ring

theorem liouville_induced_sum (ξ : DirichletCharacter ℂ r) (hl : l ≠ 0) (h : q = r*l)
    (m n : ℕ) :
    (∑ i ∈ Ioc m n, (liouville i : ℂ) * changeLevel (show r ∣ q from ⟨l,h⟩) ξ i) =
      ∑ d ∈ l.divisors, (μ d : ℂ) * (((liouville d : ℂ) * ξ d) * ∑ j ∈ Ioc (m/d) (n/d), (liouville j : ℂ) * ξ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ l.divisors, if d ∣ i then (μ d : ℂ) * ((liouville i : ℂ) * ξ i) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [induced_nat ξ h, ← sum_filter, ← sum_mul, coprime_sum hl i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, parity_multiples ξ (Nat.pos_of_mem_divisors hd)]

end SpectralChen.Parity
