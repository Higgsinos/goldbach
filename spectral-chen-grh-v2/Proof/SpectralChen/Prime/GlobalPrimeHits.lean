import SpectralChen.Transfer.GlobalResolventPrime
import SpectralChen.Prime.GlobalStarCosts

/-! Boolean monomials are congruences with the exact modulus Q times
the list product. We also record the elementary upper bound that is
valid above the square-root threshold. -/
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Quadratic
open Finset Real
open scoped Classical

variable {N q d : ℕ} {z : ℝ} {J : List ℕ}

theorem list_primes_pos (hp : ∀ p ∈ J, Nat.Prime p) : 0 < J.prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hp p List.mem_cons_self).pos (ih fun r h => hp r (List.mem_cons_of_mem p h))

theorem list_coprime (h : ∀ p ∈ J, Nat.Coprime q p) : Nat.Coprime q J.prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right]
    exact ⟨h p List.mem_cons_self,ih fun r hr => h r (List.mem_cons_of_mem p hr)⟩

theorem head_coprime (hp : Nat.Prime q) (hd : q ∉ J)
    (hj : ∀ p ∈ J, Nat.Prime p) : q.Coprime J.prod :=
  list_coprime fun p h =>
    (Nat.coprime_primes hp (hj p h)).mpr (fun he => hd (he.symm ▸ h))

theorem hit_prod {n : ℕ} (hn : n < N) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬ p ∣ N) :
    (J.map (fun p => hit N p (residue N n))).prod = if J.prod ∣ N-n then 1 else 0 := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hd,hJ⟩ := List.nodup_cons.mp hJ
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    have ha' : ∀ r ∈ J, ¬ r ∣ N := fun r h => ha r (List.mem_cons_of_mem p h)
    have hc := head_coprime (hp p List.mem_cons_self) hd hp'
    have he : n % p = N % p ↔ p ∣ N-n := Nat.modEq_iff_dvd' hn.le
    have he' : p * J.prod ∣ N-n ↔ p ∣ N-n ∧ J.prod ∣ N-n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih hJ hp' ha']
    by_cases h : p ∣ N-n <;>
      simp [hit,residue,ha p List.mem_cons_self,he,he',h]

theorem primeRows_hits (hc : q.Coprime J.prod) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬ p ∣ N) :
    primeRows N z q (fun ω => (J.map (fun p => hit N p ω)).prod) =
      ap N (q*J.prod) (starWeight N (starPrimes N z q)) / ((N:ℝ)/6) := by
  unfold primeRows ap
  rw [sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then starWeight N (starPrimes N z q) n /
    ((N:ℝ)/6) else 0) * (J.map (fun p => hit N p (residue N n))).prod) = _
  refine sum_congr rfl fun n hn => ?_
  rw [hit_prod (mem_range.mp hn) hJ hp ha]
  have he' : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hq : q ∣ N-n <;> by_cases hj : J.prod ∣ N-n <;> simp [hq,hj,he']

theorem integer_ap_cap (hd : 0 < d) (N : ℕ) (E : Finset ℕ) :
    ap N d (starWeight N E) ≤ ((N:ℝ)/d) * (log N/4) := by
  let s := (range N).filter fun n => d ∣ N-n
  have ht (n : ℕ) (hn : n ∈ s) : n < N ∧ d ∣ N-n :=
    ⟨mem_range.mp (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun n => (N-n)/d) ?_ ?_
      · intro n h
        obtain ⟨hl,he⟩ := ht n h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-n) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  unfold ap
  rw [← sum_filter]
  calc
    _ ≤ ∑ _t ∈ s, log N/4 := by
      apply sum_le_sum
      intro t ht'
      have hn := (ht t ht').1
      apply (star_le_von _ hn).trans
      have hlog : log t ≤ log N := by
        by_cases h : t = 0
        · simp only [h,Nat.cast_zero,log_zero]
          exact log_natCast_nonneg N
        exact log_le_log (by positivity) (by exact_mod_cast hn.le)
      unfold vonWeight
      linarith only [ArithmeticFunction.vonMangoldt_le_log (n:=t),hlog,
        mul_le_mul_of_nonneg_left (kernel_bounds hn).2 (ArithmeticFunction.vonMangoldt_nonneg (n:=t))]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem primeRows_hits_cap (hN : 0 < N) (hq : 0 < q)
    (hc : q.Coprime J.prod) (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p)
    (ha : ∀ p ∈ J, ¬ p ∣ N) :
    primeRows N z q (fun ω => (J.map (fun p => hit N p ω)).prod) ≤
      (3/2:ℝ)*log N / ((q:ℝ)*(J.prod:ℝ)) := by
  rw [primeRows_hits hc hJ hp ha]
  have hj := list_primes_pos hp
  apply (div_le_div_of_nonneg_right (integer_ap_cap (Nat.mul_pos hq hj) _ _)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans
  rw [Nat.cast_mul]
  field_simp
  linarith

#print axioms primeRows_hits_cap
end SpectralChen.Resolvent
