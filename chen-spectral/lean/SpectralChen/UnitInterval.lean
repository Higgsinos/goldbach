import SpectralChen.Progressions
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Exact normalization of a univariate divisor moment

The interval is closed and its endpoints need not be integers. Möbius
inversion on the prime factors of N gives the density of the units.
-/

noncomputable section
namespace SpectralChen.Matrix

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def interval (N : ℕ) := Finset.Ioc ((N-1)/4) (3*N/4)
def count (s : Finset ℕ) (q : ℕ) : ℝ := ((s.filter (fun m => q ∣ m)).card : ℝ)

theorem interval_center {N : ℕ} (hN : 0 < N) :
    center N = (interval N).filter fun m => m.Coprime N := by
  ext m
  simp only [mem_center,interval,Finset.mem_filter, Finset.mem_Ioc]
  omega

lemma count_sum (s : Finset ℕ) (q : ℕ) :
    count s q = ∑ m ∈ s, if q ∣ m then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma raw_count (N q : ℕ) :
    count (interval N) q = ((3*N/(4*q) : ℕ) : ℝ) - (((N-1)/(4*q) : ℕ) : ℝ) := by
  let u := (3*N)/4
  let l := (N-1)/4
  have h : l ≤ u := by dsimp [l,u]; omega
  have hh : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have hsub : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  change (((Finset.Ioc l u).filter (q ∣ ·)).card : ℝ) = _
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hh, hx, Finset.card_sdiff_of_subset hsub,Nat.cast_sub
    (Finset.card_le_card hsub),Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]
  simp [l,u,Nat.div_div_eq_div_mul]

lemma floor_bounds (x : ℕ) {k : ℕ} (hk : 0 < k) :
    ((x/k : ℕ) : ℝ)*k ≤ x ∧ (x:ℝ) < (((x/k:ℕ):ℝ)+1)*k := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x k
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ x hk

theorem interval_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    |count (interval N) q - (N:ℝ)/(2*q)| ≤ 2 := by
  have ht : 0 < 4*q := by omega
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N) ht
  obtain ⟨hl,hl'⟩ := floor_bounds (N-1) ht
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one] at hu hu' hl hl'
  rw [raw_count,abs_le]
  constructor <;> field_simp <;> linarith

lemma moebius_coprime {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) =
    if m.Coprime N then (1:ℝ) else 0 := by
  have hg : m.gcd N ≠ 0 := by simp [Nat.gcd_eq_zero_iff,hN]
  have hs : N.divisors.filter (· ∣ m) = (m.gcd N).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hN, hg, and_comm]
  rw [← Finset.sum_filter,hs]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f (m.gcd N)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  simp only [Nat.coprime_iff_gcd_eq_one]
  have he := congrArg (Int.cast : ℤ → ℝ) hh
  push_cast at he
  exact he

theorem totient_sum {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/d)) = (N.totient:ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => (m.totient : ℝ)) (g := fun m => (m : ℝ))).mp
    (fun m _ => by exact_mod_cast Nat.sum_totient m) N hN
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * y)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]

theorem unit_count {N q : ℕ} (hN : 0 < N) (hc : q.Coprime N) :
    count (center N) q = ∑ d ∈ N.divisors, (μ d : ℝ) * count (interval N) (d*q) := by
  rw [interval_center hN, count_sum,Finset.sum_filter]
  simp_rw [count_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  trans (if q ∣ m then (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) else 0)
  · rw [moebius_coprime hN.ne']
    split <;> split <;> simp_all
  · rw [Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d.Coprime q := hc.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hi : d*q ∣ m ↔ d ∣ m ∧ q ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right d q).trans h,(dvd_mul_left q d).trans h⟩,
       fun h => hdq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ht : q ∣ m <;> by_cases hu : d ∣ m <;> simp [ht,hu,hi]

theorem unit_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (hc : q.Coprime N) :
    |count (center N) q - (N.totient:ℝ)/(2*q)| ≤ 2 * N.divisors.card := by
  have hmain : (N.totient:ℝ)/(2*q) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/(2*(d*q:ℕ))) := by
    rw [← totient_sum hN,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [unit_count hN hc,hmain,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (2:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
        (interval_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hq))
    _ = _ := by simp [mul_comm]

end SpectralChen.Matrix
