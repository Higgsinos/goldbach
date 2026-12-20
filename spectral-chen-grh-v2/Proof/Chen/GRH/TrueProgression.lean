import Chen.GRH.TrueWindow
import SpectralChen.Prime.GlobalPrimeHits
import SpectralChen.Transfer.GlobalResolventReference

/-!
# A uniform progression estimate on the exact starred sample

At a modulus supported on deleted bases, induction of a character
does not change a single nonzero summand.  All primitive conductors
are at most the modulus.  Orthogonality therefore gives one uniform
bound for every Boolean monomial in the seven-coordinate expansion.
-/
noncomputable section
namespace SignedReflection.Targets
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent
open Finset Real
open scoped Classical

variable {N q d f : ℕ} {z : ℝ} {J P : List ℕ}

theorem induced_star {E : Finset ℕ}
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) (χ : DirichletCharacter ℂ d) :
    transform N (starWeight N E) χ = starQ N E χ.primitiveCharacter := by
  unfold transform starQ
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime d
  · have hh : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [hh]
  suffices starWeight N E n = 0 by rw [this]; simp
  by_cases hp : IsPrimePow n
  · obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hd : p ∣ d := by
      by_contra hn
      exact h ((hprime.coprime_iff_not_dvd.mpr hn).pow_left k)
    rw [starWeight_pow N E hprime hk.ne',ite_eq_left (he p hprime hd)]
  · simp [starWeight,vonWeight,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem coeff_sqrt (hL : 42 ≤ log N) (hf : 0 < f) (h : (f:ℝ) ≤ √N) :
    C f + 0.001 ≤ log N / 6 := by
  have hi := log_le_log (by exact_mod_cast hf : (0:ℝ) < f) h
  rw [log_sqrt (by positivity)] at hi
  unfold C eta delta
  split <;> linarith only [hL,hi]

theorem GRH.star_modulus (g : GRH) [NeZero d]
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (starWeight N (starPrimes N z q)) χ - centerTerm N χ.conductor‖ ≤
      √N * (log N/6) := by
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [induced_star he]
  exact (g.quadratic_star hL hz q hf χ.primitiveCharacter_isPrimitive).trans
    (mul_le_mul_of_nonneg_left (coeff_sqrt hL (NeZero.pos _) hf) (sqrt_nonneg _))

theorem GRH.ap_star (g : GRH)
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (hd : 0 < d) (h : (d:ℝ) ≤ √N)
    (hn : N.Coprime d) (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    |ap N d (starWeight N (starPrimes N z q)) / ((N:ℝ)/6) - 1/(d.totient:ℝ)| ≤
      log N / √N := by
  have : NeZero d := ⟨hd.ne'⟩
  have h0 : (0:ℝ) < N := by
    by_contra! hn'
    have : N = 0 := by exact_mod_cast (le_antisymm hn' (Nat.cast_nonneg _))
    norm_num [this] at hL
  have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hχ := sum_le_sum (s:=univ) (fun χ _ => g.star_modulus hL hz h he χ)
  rw [sum_const,card_univ,char_card,nsmul_eq_mul] at hχ
  have hb := (ap_error hn (starWeight N (starPrimes N z q))).trans
    (div_le_div_of_nonneg_right hχ ht.le)
  rw [mul_div_cancel_left₀ _ ht.ne',main, prod_empty,mul_one] at hb
  have hh : (0:ℝ) < (N:ℝ)/6 := by positivity
  rw [show 1/(d.totient:ℝ) = ((N:ℝ)/6/d.totient)/((N:ℝ)/6) by field_simp,
    ← sub_div,abs_div,abs_of_pos hh]
  apply (div_le_div_of_nonneg_right hb hh.le).trans
  have hs : 0 < √N := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt h0.le]

theorem totient_list (hJ : J.Nodup) (hp : ∀ p ∈ J, Nat.Prime p) :
    1/(J.prod.totient:ℝ) = (J.map SpectralChen.Resolvent.g).prod := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hd,hJ⟩ := List.nodup_cons.mp hJ
    have hp' : ∀ r ∈ J, Nat.Prime r := fun r hr => hp r (List.mem_cons_of_mem p hr)
    have hp0 := hp p List.mem_cons_self
    rw [List.prod_cons,Nat.totient_mul (head_coprime hp0 hd hp'),Nat.totient_prime hp0,
      Nat.cast_mul,Nat.cast_sub hp0.one_lt.le,Nat.cast_one,List.map_cons,List.prod_cons,
      ← ih hJ hp',SpectralChen.Resolvent.g]
    simp [div_eq_mul_inv,mul_comm]

theorem prime_of_list_dvd {p : ℕ} (hp : p.Prime) (hj : ∀ r ∈ J, Nat.Prime r)
    (hd : p ∣ J.prod) : p ∈ J := by
  induction J with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons r J ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hj r List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hj s (List.mem_cons_of_mem r hs)) h)

theorem GRH.joint_hits (G : GRH)
    (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (hq : q = 1 ∨ q.Prime)
    (hqN : N.Coprime q) (hP : (P ++ seven).Nodup) (hJ : J.Nodup)
    (hjp : J ⊆ P ++ seven) (hp : ∀ p ∈ J, Nat.Prime p ∧ (p:ℝ) ≤ z)
    (ha : ∀ p ∈ J, ¬ p ∣ N) (hc : q.Coprime J.prod)
    (h : ((q * J.prod:ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (bits N J)| ≤
      log N / √N := by
  have hj : ∀ p ∈ J, Nat.Prime p := fun p h => (hp p h).1
  have he : ∀ p, Nat.Prime p → p ∣ q * J.prod → p ∈ starPrimes N z q := by
    intro p hh hd
    rcases hh.dvd_mul.mp hd with hq' | hj'
    · rcases hq with rfl | hqp
      · exact (hh.not_dvd_one hq').elim
      have e := (Nat.prime_dvd_prime_iff_eq hh hqp).mp hq'
      exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr e,hh⟩)
    · have hv := (hp p (prime_of_list_dvd hh hj hj')).2
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hv)),hh⟩))
  have hq' : 0 < q := hq.elim (by rintro rfl; trivial) Nat.Prime.pos
  have hd := Nat.mul_pos hq' (list_primes_pos hj)
  have hN := Nat.coprime_mul_iff_right.mpr ⟨hqN,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have he' : 1/((q * J.prod).totient:ℝ) =
      (1/(q.totient:ℝ)) * (J.map SpectralChen.Resolvent.g).prod := by
    rw [Nat.totient_mul hc,Nat.cast_mul,← totient_list hJ hj]
    ring
  have hu := G.ap_star hL hz hd h hN he
  rw [he'] at hu
  change |(SpectralChen.Resolvent.primeRows N z q - primeReference P q)
      (fun ω => (J.map (fun p => hit N p ω)).prod)| ≤ _
  rw [LinearMap.sub_apply,reference_hits hP hJ hjp ha,primeRows_hits hc hJ hj ha]
  exact hu

#print axioms GRH.ap_star
#print axioms GRH.joint_hits
end SignedReflection.Targets
