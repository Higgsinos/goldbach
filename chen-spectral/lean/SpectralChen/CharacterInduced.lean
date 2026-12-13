import SpectralChen.CharacterInterval
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Interval estimates after induction to a larger modulus

An exact finite decomposition over the divisors of the complementary
level records the coprimality correction. The resulting loss is at most
the number of these divisors.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset ArithmeticFunction DirichletCharacter
open scoped ArithmeticFunction.Moebius
variable {q r l : ℕ}

theorem coprime_sum {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    (∑ d ∈ l.divisors with d ∣ n, (μ d : ℂ)) =
      if n.Coprime l then 1 else 0 := by
  have hgcd : Nat.gcd n l ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hl))
  have hs : (l.divisors.filter fun d => d ∣ n) = (Nat.gcd n l).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hμ : (μ : ArithmeticFunction ℂ) * zeta = 1 := by
    rw [mul_comm, coe_zeta_mul_coe_moebius]
  simp only [hs, Nat.coprime_iff_gcd_eq_one]
  rw [← ArithmeticFunction.one_apply, ← hμ,
    coe_mul_zeta_apply]
  rfl

theorem sum_on_multiples (ξ : DirichletCharacter ℂ r) {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    (∑ i ∈ Ioc m n with d ∣ i, ξ i) =
      ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j := by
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
    rw [Nat.cast_mul, map_mul, mul_comm]

theorem induced_interval_eq (ξ : DirichletCharacter ℂ r) (hl : l ≠ 0) (h : q = r*l)
    (m n : ℕ) :
    (∑ i ∈ Ioc m n, changeLevel (show r ∣ q from ⟨l,h⟩) ξ i) =
      ∑ d ∈ l.divisors, (μ d : ℂ) * (ξ d * ∑ j ∈ Ioc (m/d) (n/d), ξ j) := by
  calc
    _ = ∑ i ∈ Ioc m n, ∑ d ∈ l.divisors, if d ∣ i then (μ d : ℂ) * ξ i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [induced_nat ξ h, ← sum_filter, ← sum_mul, coprime_sum hl i]
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, sum_on_multiples ξ (Nat.pos_of_mem_divisors hd)]

theorem induced_interval [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (m n : ℕ) :
    ‖∑ i ∈ Ioc m n, χ i‖ ≤
      ((q / χ.conductor).divisors.card : ℝ) *
         (Real.sqrt χ.conductor * (1 + Real.log χ.conductor)) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ξ := χ.primitiveCharacter
  let l := q / χ.conductor
  have h : q = χ.conductor * l := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
  have hl : l ≠ 0 := by
    intro he
    exact NeZero.ne q (by rw [h, he, mul_zero])
  have hi := induced_interval_eq ξ hl h m n
  unfold ξ at hi
  rw [changeLevel_primitiveCharacter] at hi
  rw [hi]
  refine (norm_sum_le _ _).trans ?_
  have hnξ : ξ ≠ 1 := mt (conductor_decomposition χ).2.2.2.1.mp hne
  let B := Real.sqrt χ.conductor * (1 + Real.log χ.conductor)
  calc
    _ ≤ ∑ _ ∈ l.divisors, B := by
      apply sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine le_trans (mul_le_of_le_one_left (by positivity) hμ) ?_
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one _)) ?_
      have he : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [he]
      exact primitive_interval χ.primitiveCharacter_isPrimitive hnξ _ _
    _ = _ := by simp [l,B]

end SpectralChen.LargeSieve
