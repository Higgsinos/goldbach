import SpectralChen.Transfer.GlobalResolventSample
import SpectralChen.Prime.GlobalStarSample
import SpectralChen.Count.GlobalCoverage

/-! The actual arithmetic functional at the prime and marked roots.
The mask of a forced miss can be omitted because the star has removed
all powers with the same base as a prime divisor of N. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open ArithmeticFunction Finset
open scoped Classical

def primeRows (N : ℕ) (z : ℝ) (q : ℕ) : Average :=
  weightedRows N (range N) id fun n =>
    if q ∣ N-n then starWeight N (starPrimes N z q) n / ((N:ℝ)/6) else 0

variable {N q n : ℕ} {z : ℝ}

theorem mask_value (P : List ℕ) (hn : n < N) :
    prefixMask N P (residue N n) =
      if ∀ p ∈ P, p ∣ N ∨ ¬ p ∣ N-n then 1 else 0 := by
  induction P with
  | nil => simp [prefixMask]
  | cons p P ih =>
    have he : n % p = N % p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
    rw [prefixMask,SignedStep.extend,ih]
    by_cases hd : p ∣ N
    · simp [hit,hd]
    by_cases hp : p ∣ N-n <;> simp [hit,residue,he,hd,hp]

theorem mask_rough {P : List ℕ} (he : Even N) (hn : n < N)
    (hp : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hw : starWeight N (starPrimes N z q) n ≠ 0) :
    (∀ p ∈ P, p ∣ N ∨ ¬ p ∣ N-n) ↔ rough z (N-n) := by
  have hpow : IsPrimePow n := by
    by_contra h
    simp [starWeight,vonWeight,vonMangoldt_eq_zero_iff.mpr h] at hw
  have hgood (p : ℕ) (hpr : p.Prime) (hd : p ∣ N-n) : ¬ p ∣ N := by
    intro hd'
    have hpn : p ∣ n := (Nat.dvd_sub_iff_right hn.le hd').mp hd
    have hbase : p = n.minFac := by
      rw [← hpow.minFac_pow_factorization_eq] at hpn
      exact (Nat.prime_dvd_prime_iff_eq hpr (Nat.minFac_prime hpow.ne_one)).mp
        (hpr.dvd_of_dvd_pow hpn)
    have hmem : n.minFac ∈ starPrimes N z q := by
      rw [← hbase,mem_starPrimes (by omega : 0 < N)]
      exact ⟨hpr,Or.inr (Or.inl hd')⟩
    exact hw (ite_eq_left hmem)
  constructor
  · intro h p hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hnd := hgood p hpr hd
    have h3 : 3 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp he)
      have := hpr.two_le
      omega
    exact lt_of_not_ge fun hz => ((h p ((hp p).mpr ⟨hpr,h3,hz⟩)).resolve_left hnd) hd
  · intro h p hm
    obtain ⟨hpr,_,hz⟩ := (hp p).mp hm
    exact Or.inr fun hd => (h p (hpr.mem_primeFactors hd (by omega))).not_ge hz

theorem primeRows_root {P : List ℕ} (he : Even N)
    (hp : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    primeRows N z q (prefixMask N P) = starred N z q / ((N:ℝ)/6) := by
  unfold primeRows starred
  rw [Finset.sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * prefixMask N P (residue N n)) = _
  apply sum_congr rfl
  intro n hn
  rw [mask_value P (mem_range.mp hn)]
  by_cases hw : starWeight N (starPrimes N z q) n = 0
  · simp [hw]
  simp only [mask_rough he (mem_range.mp hn) hp hw]
  by_cases hd : q ∣ N-n <;> by_cases hr : rough z (N-n) <;> simp [hd,hr]

open SpectralChen.Intervals.Rows (V B V_pos B_pos)

def primeSample (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) (key : ℝ) (ref : Average) : Sample :=
  ⟨N,q,false,key,V N z / v (P ++ seven),primeRows N z q,ref,P⟩

structure PrimeInput (N : ℕ) (z : ℝ) (q : ℕ) (P : List ℕ) (key : ℝ) (ref : Average) : Prop where
  cover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  reference : ref (prefixMask N (P ++ seven)) = V N z / (q.totient:ℝ)
  clock : key / v (P ++ seven) ≤ 1.005 * (0.089 * Real.log N)
  estimates : (primeSample N z q P key ref).Estimates

namespace PrimeInput
variable {P : List ℕ} {key : ℝ} {ref : Average} (h : PrimeInput N z q P key ref)
include h

theorem v_positive : 0 < v (P ++ seven) :=
  v_pos h.estimates.odd

theorem identity (hn : 4 ≤ N) (he : Even N) (hq : 0 < q) :
    starred N z q * (q.totient : ℝ) = B .first N z *
      (1 + 1.005 * ((primeSample N z q P key ref).node P []).2) := by
  have hv := h.v_positive
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (primeSample N z q P key ref).factor [] =
      q.totient / ((V N z / v (P ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [Sample.node,state,Sample.E,SignedStep.measure,hfac]
  simp only [primeSample,mul_one,LinearMap.sub_apply,
    SignedStep.packet,B]
  rw [primeRows_root he h.cover,h.reference]
  field_simp
  ring

theorem scale {i : ℕ} (hn : 4 ≤ N)
    (hi : x i ≤ (0.496 - Real.log q / Real.log N) / (1.005*0.089)) :
    x i ≤ ((primeSample N z q P key ref).node P []).1 := by
  have hN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hk : 0 < key := h.estimates.positive
  have hv := h.v_positive
  have hx : 0 ≤ x i := by unfold x; positivity
  have hclock := mul_le_mul_of_nonneg_left h.clock hx
  change x i ≤ (0.496 * Real.log N - (Real.log q + 0)) / (key / v (P ++ seven))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by norm_num)] at hi
  have hu := mul_le_mul_of_nonneg_right hi hN.le
  rw [sub_mul,div_mul_cancel₀ _ hN.ne'] at hu
  linarith only [hclock,hu]

theorem marked (hn : 4 ≤ N) (he : Even N) (hq : Nat.Prime q)
    {i : ℕ} (hi : 32 ≤ i) (hi' : i ≤ 180)
    (hs : x i ≤ (0.496 - Real.log q / Real.log N) / (1.005*0.089)) :
    starred N z q ≤ B .first N z * (1 + 1.005*((points false i:ℝ)/1000000000)) *
      (1/((q:ℝ)-1)) := by
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp := h.estimates.root (b := false) (i := i) hi hi' (h.scale hn hs)
  have ht := h.identity hn he hq.pos
  rw [Nat.totient_prime hq,Nat.cast_sub hq.one_lt.le,Nat.cast_one] at ht
  rw [← div_eq_mul_one_div,le_div_iff₀ (by linarith : (0:ℝ) < q-1),ht]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first z).le
  change ((primeSample N z q P key ref).node P []).2 ≤ (points false i:ℝ)/1000000000 at hp
  linarith only [hp]

end PrimeInput

theorem PrimeInput.unmarked {P : List ℕ} {key : ℝ} {ref : Average}
    (h : PrimeInput N z 1 P key ref) (hn : 4 ≤ N) (he : Even N) :
    B .first N z * (1 - 1.005*((points true 177:ℝ)/1000000000)) ≤ starred N z 1 := by
  have hs : x 177 ≤ (0.496 - Real.log (1:ℕ) / Real.log N) / (1.005*0.089) := by
    norm_num [x]
  have hp := h.estimates.root (b := true) (i := 177) (by decide) (by decide) (h.scale hn hs)
  have ht := h.identity hn he (by decide)
  rw [Nat.totient_one,Nat.cast_one,mul_one] at ht
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (B_pos hn .first z).le
  change -((primeSample N z 1 P key ref).node P []).2 ≤ (points true 177:ℝ)/1000000000 at hp
  linarith only [hp]

end SpectralChen.Resolvent

#print axioms SpectralChen.Resolvent.PrimeInput.marked
#print axioms SpectralChen.Resolvent.PrimeInput.unmarked
