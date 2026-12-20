import Second.Rows.ActualDensity
import Second.Flow.Actual
import SpectralChen.Reflection.GlobalOrderedArchHit

/-! Support and normalization of the actual complete tensor measure. -/
noncomputable section
namespace Second.Rows.ActualDensity

open Finset Real
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open Second.Flow

/-- All deleted bases, including both external prime factors of a
product mark. -/
def deletedBases (N : ℕ) (Z : ℝ) (Q : ℕ) : Finset ℕ :=
  ((range (⌊exp Z⌋₊+1)).filter Nat.Prime ∪ N.primeFactors) ∪ Q.primeFactors

theorem mem_deletedBases {N Q p : ℕ} {Z : ℝ} (hN : 0 < N) (hQ : 0 < Q) (hp : p.Prime) :
    p ∈ deletedBases N Z Q ↔ log p ≤ Z ∨ p ∣ N ∨ p ∣ Q := by
  have hlow : p ≤ ⌊exp Z⌋₊ ↔ log p ≤ Z := by
    rw [Nat.le_floor_iff (exp_pos Z).le,log_le_iff_le_exp (by exact_mod_cast hp.pos)]
  have hn : p ∈ N.primeFactors ↔ p ∣ N := ⟨Nat.dvd_of_mem_primeFactors,fun h => hp.mem_primeFactors h hN.ne'⟩
  have hq : p ∈ Q.primeFactors ↔ p ∣ Q := ⟨Nat.dvd_of_mem_primeFactors,fun h => hp.mem_primeFactors h hQ.ne'⟩
  simp only [deletedBases,mem_union,mem_filter,mem_range,Nat.lt_succ_iff,hlow,hp,and_true,hn,hq]
  tauto

theorem deletedBases_prime {N Q p : ℕ} {Z : ℝ} (hp : p ∈ deletedBases N Z Q) : p.Prime := by
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2
    · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

theorem starWeightQ_eq (N : ℕ) (Z : ℝ) (Q : ℕ) (hN : 0 < N) (hQ : 0 < Q) (t : ℕ) :
    starWeightQ N Z Q t =
      SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z Q) t := by
  by_cases ht : IsPrimePow t
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff t).mp ht
    unfold starWeightQ Second.Rows.starWeight SpectralChen.Intervals.Rows.Quadratic.starWeight
    rw [Nat.pow_minFac hk.ne',hp.minFac_eq]
    simp only [mem_deletedBases hN hQ hp]
    by_cases h : p ∣ Q <;> by_cases h' : log p ≤ Z <;> by_cases hN' : p ∣ N <;>
      simp [h,h',hN',vonWeighted,SpectralChen.Intervals.Rows.Quadratic.vonWeight,
        SpectralChen.Intervals.Rows.Quadratic.kernel,w]
  · simp [starWeightQ,Second.Rows.starWeight,SpectralChen.Intervals.Rows.Quadratic.starWeight,
      vonWeighted,SpectralChen.Intervals.Rows.Quadratic.vonWeight,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ht]

theorem normWeight_coprime_low {N Q t : ℕ} {Z : ℝ}
    (hn : normWeight N Z Q t ≠ 0) {p : ℕ} (hp : p ∈ lowPrimes Z) : t.Coprime p := by
  unfold normWeight at hn
  split at hn
  swap
  · exact (hn rfl).elim
  have hs : starWeightQ N Z Q t ≠ 0 := by
    intro h
    simp [h] at hn
  unfold starWeightQ at hs
  split at hs
  · exact (hs rfl).elim
  unfold Second.Rows.starWeight at hs
  split at hs
  · exact (hs rfl).elim
  rename_i hdel
  have hpow : IsPrimePow t := by
    by_contra h
    simp [vonWeighted,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h] at hs
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff t).mp hpow
  rw [Nat.pow_minFac hk.ne',hq.minFac_eq] at hdel
  have hne : q ≠ p := by
    intro he
    rw [he] at hdel
    exact hdel (Or.inl (lowPrime_spec hp).2.2)
  exact ((Nat.coprime_primes hq (lowPrime_spec hp).1).mpr hne).pow_left _

theorem normWeight_support (N : ℕ) (Z : ℝ) (Q : ℕ) (A : Finset (I Z)) :
    Support N (modeList A).prod (normWeight N Z Q) := by
  intro t ht hne
  rw [modeList,prod_map_toList,Nat.coprime_prod_right_iff]
  intro p hp
  exact normWeight_coprime_low hne p.property

theorem normWeight_coprime_N {N Q t : ℕ} {Z : ℝ} (hne : normWeight N Z Q t ≠ 0) :
    t.Coprime N := by
  unfold normWeight at hne
  split at hne
  swap
  · exact (hne rfl).elim
  have hs : starWeightQ N Z Q t ≠ 0 := by
    intro h
    simp [h] at hne
  unfold starWeightQ at hs
  split at hs
  · exact (hs rfl).elim
  unfold Second.Rows.starWeight at hs
  split at hs
  · exact (hs rfl).elim
  rename_i hdel
  have hpow : IsPrimePow t := by
    by_contra h
    simp [vonWeighted,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h] at hs
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff t).mp hpow
  rw [Nat.pow_minFac hk.ne',hq.minFac_eq] at hdel
  exact ((hq.coprime_iff_not_dvd).mpr (fun h => hdel (Or.inr h))).pow_left _

theorem activeCount_eq_K {N t : ℕ} {Z : ℝ} (hN : Even N) (ht : t < N)
    (hcop : t.Coprime N) :
    activeCount N Z (hit N t Z) = K (N-t) Z := by
  have hm : 0 < N-t := by omega
  have hC := (Nat.coprime_self_sub_left ht.le).mpr hcop
  let S : Finset (I Z) := univ.filter fun p => active N Z p ∧ hit N t Z p = true
  have hset : S.map ⟨Subtype.val,Subtype.val_injective⟩ = low (N-t) Z := by
    unfold low
    ext p
    simp only [S,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.coeFn_mk,active,hit,decide_eq_true_eq]
    constructor
    · rintro ⟨q,⟨ha,hd⟩,rfl⟩
      have hh := lowPrime_spec q.property
      exact ⟨hh.1.mem_primeFactors hd hm.ne',hh.2.2⟩
    · rintro ⟨hp,hZ⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hnd : ¬ p ∣ N := fun h => hpr.ne_one ((hC.of_dvd_left hd).eq_one_of_dvd h)
      have h2 : p ≠ 2 := fun h => hnd (h.symm ▸ (even_iff_two_dvd.mp hN))
      have h3 : 3 ≤ p := by have := hpr.two_le; omega
      have hl : (p:ℝ) ≤ exp Z := (log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hZ
      have hp' : p ∈ lowPrimes Z := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hl)),hpr,h3⟩
      exact ⟨⟨p,hp'⟩,⟨hnd,hd⟩,rfl⟩
  unfold activeCount K
  calc
    S.card = (S.map ⟨Subtype.val,Subtype.val_injective⟩).card := (card_map _).symm
    _ = _ := by rw [hset]

theorem true_star_trace (N : ℕ) (Z : ℝ) (Q : ℕ) (hN : Even N) (u : ℕ → ℝ) :
    trace (r Z) (fun s => actual N Z Q s * u (activeCount N Z s)) =
      ∑ t ∈ range N, normWeight N Z Q t * u (K (N-t) Z) := by
  rw [active_observable_trace]
  apply sum_congr rfl
  intro t ht
  by_cases hn : normWeight N Z Q t = 0
  · simp [hn]
  · rw [activeCount_eq_K hN (mem_range.mp ht) (normWeight_coprime_N hn)]

/-- Normalize any uniform band on the starred progression to the
unit principal term of the low-prime tensor. -/
theorem normalize_band {N Q d : ℕ} {Z e : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (h : Band N d
      (fun t => if Q ∣ N-t then SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z Q) t
        else 0)
      ((N:ℝ)/6/Q.totient) e) :
    Band N d (normWeight N Z Q) 1 (((Q.totient:ℝ)/((N:ℝ)/6))*e) := by
  intro χ
  let a : ℝ := (Q.totient:ℝ)/((N:ℝ)/6)
  have ha : 0 < a := by unfold a; positivity [Nat.totient_pos.mpr hQ]
  have he : transform N (normWeight N Z Q) χ =
      (a:ℂ)*transform N
        (fun t => if Q ∣ N-t then SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z Q) t
          else 0) χ := by
    unfold transform
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    unfold normWeight a
    rw [starWeightQ_eq N Z Q hN hQ]
    by_cases hc : Q ∣ N-t <;> simp [hc] <;> push_cast <;> ring
  have he' : (if χ = 1 then (1:ℂ) else 0) =
    (a:ℂ)*(if χ = 1 then (((N:ℝ)/6/Q.totient:ℝ):ℂ) else 0) := by
    split
    · push_cast
      have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hQ' : (Q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hQ).ne'
      dsimp [a]
      push_cast
      field_simp [hN',hQ']
    · simp
  simp only [Complex.ofReal_one]
  rw [he,he',← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (h χ) ha.le

end Second.Rows.ActualDensity


