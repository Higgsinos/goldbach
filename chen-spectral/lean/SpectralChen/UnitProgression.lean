import SpectralChen.ShiftInterval
import SpectralChen.CrossedModuli

/-!
# The elementary principal terms of the two-modulus calculation

The two errors have the same absolute constant. In the second estimate
the character orthogonality factor 1/φ(q) stays outside the error.
-/

noncomputable section
namespace SpectralChen.Matrix
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma unit_weight {N : ℕ} (hN : 0 < N) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s.filter (fun x => x.Coprime N), f m) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ∑ m ∈ s, if d ∣ m then f m else 0 := by
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  trans (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) * f m
  · rw [moebius_coprime hN.ne', ite_mul, one_mul, zero_mul]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d _
    split <;> simp

lemma weighted_error {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (k : ℝ)
    (h : ∀ d ∈ N.divisors, |f d - ((N:ℝ)/d)*k| ≤ 4) :
    |(∑ d ∈ N.divisors, (μ d:ℝ)*f d) - (N.totient:ℝ)*k| ≤
      4 * (N.divisors.card:ℝ) := by
  rw [← totient_sum hN,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (4:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [mul_assoc,← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h d hd)
    _ = _ := by simp [mul_comm]

lemma inter_expand {N l : ℕ} (q : ℕ) (hN : 0 < N) (hlN : l.Coprime N) :
    (intersections N l q : ℝ) = ∑ d ∈ N.divisors, (μ d:ℝ) * rawPair N (d*l) q := by
  have he : (intersections N l q : ℝ) =
      ∑ m ∈ center N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]
    rfl
  rw [he,interval_center hN,unit_weight hN]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdl := hlN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hi : d*l ∣ m ↔ d ∣ m ∧ l ∣ m :=
    ⟨fun h => ⟨(dvd_mul_right d l).trans h,(dvd_mul_left l d).trans h⟩,
       fun h => hdl.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hi, and_assoc]
  split_ifs <;> tauto

theorem inter_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hlN : l.Coprime N) (hqN : q.Coprime N) :
    |(intersections N l q : ℝ) - expected N l q| ≤ 4 * (N.divisors.card : ℝ) := by
  by_cases hc : l.Coprime q
  · rw [inter_expand q hN hlN,expected,ite_eq_left hc,div_eq_mul_one_div]
    apply weighted_error hN
    intro d hd
    have hdq := hqN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hdlq := Nat.coprime_mul_iff_left.mpr ⟨hdq,hc⟩
    have h := rawPair_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hl) hq hdlq
    have he : (N:ℝ)/d * (1/(2*l*q)) = N/(2*(d*l*q:ℕ):ℝ) := by
      push_cast
      ring
    rw [he]
    exact h
  · rw [(both_zero (N := N) hc).1,(both_zero (N := N) hc).2]
    simp only [Nat.cast_zero,sub_zero,abs_zero]
    positivity

lemma quotient_units {N l M : ℕ} (hM : 0 < M) :
    (((quotientInterval N l).filter (fun u => u.Coprime M)).card : ℝ) =
      ∑ d ∈ M.divisors, (μ d:ℝ) * count (interval N) (l*d) := by
  have h := unit_weight hM (quotientInterval N l) (fun _ => (1:ℝ))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [h]
  simp_rw [← quotient_count, count_sum]

theorem principal_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hqN : q.Coprime N) (hlq : l.Coprime q) :
    |(((quotientInterval N l).filter (fun u => u.Coprime (N*q))).card : ℝ) /
        (q.totient:ℝ) - expected N l q| ≤
      4 * ((N*q).divisors.card : ℝ) / (q.totient:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hM := Nat.mul_pos hN hq
  have hm : expected N l q = ((N*q).totient:ℝ) * (1/(2*l*q)) / q.totient := by
    rw [expected,ite_eq_left hlq,Nat.totient_mul hqN.symm,Nat.cast_mul]
    field_simp
  rw [quotient_units hM,hm,← sub_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply weighted_error hM
  intro d hd
  have he : ((N*q:ℕ):ℝ)/d * (1/(2*l*q)) = N/(2*(l*d:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [he]
  exact (interval_error hN (Nat.mul_pos hl (Nat.pos_of_mem_divisors hd))).trans (by norm_num)

end SpectralChen.Matrix
