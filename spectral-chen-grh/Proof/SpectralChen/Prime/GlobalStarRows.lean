import SpectralChen.Prime.GlobalStarSample

/-!
# Passing from a signed observation to the prime rows

The weighted sample includes proper powers and the endpoint N−1. For the
positive row both corrections are charged once. For a marked row we instead
pay for the small first primes that were left out of the transform.
-/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset ArithmeticFunction
open scoped Classical

variable {N t q d : ℕ} {z y : ℝ}

theorem star_nonneg (E : Finset ℕ) (ht : t < N) : 0 ≤ starWeight N E t := by
  unfold starWeight
  split
  · exact le_rfl
  · exact von_nonneg ht

theorem star_le_von (E : Finset ℕ) (ht : t < N) :
    starWeight N E t ≤ vonWeight N t := by
  unfold starWeight
  split
  · exact von_nonneg ht
  · exact le_rfl

theorem star_at_prime (hp : t.Prime) (ht : t < N) (hc : t.Coprime N) (hz : z < (t:ℝ))
    (hq : q ∣ N-t) :
    starWeight N (starPrimes N z q) t = weight .first N t := by
  have hN : 0 < N := by omega
  have hd := hp.coprime_iff_not_dvd.mp hc
  have h0 : t ≠ q := by
    rintro rfl
    exact hd ((Nat.dvd_sub_iff_left ht.le (dvd_refl t)).mp hq)
  have h1 : t ∉ (range (⌊z⌋₊+1)).filter Nat.Prime := by
    intro h
    have ht' := mem_range.mp (mem_filter.mp h).1
    by_cases hzz : 0 ≤ z
    · exact hz.not_ge ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp ht')).trans (Nat.floor_le hzz))
    · rw [Nat.floor_of_nonpos (le_of_not_ge hzz)] at ht'
      exact (not_lt.mpr hp.pos) ht'
  have h2 : t ∉ N.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  have h3 : t ∉ starPrimes N z q := by simp [starPrimes,h1,h2,h0]
  rw [starWeight, hp.minFac_eq, ite_eq_right h3, von_prime hp]
  rfl

theorem weight_first_cap (ht : t ∈ rows .first N z) :
    weight .first N t ≤ Real.log N / 4 := by
  obtain ⟨h,hp,-⟩ := mem_rows.mp ht
  have hlog := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < t)
    (by exact_mod_cast h.le : (t:ℝ) ≤ N)
  have he : weight .first N t = vonWeight N t := (von_prime hp).symm
  rw [he,vonWeight,vonMangoldt_apply_prime hp]
  linarith only [hlog,mul_le_mul_of_nonneg_left (kernel_bounds h).2 (log_natCast_nonneg t)]

theorem band_zero (hq : q ∈ band N z y) (hd : q ∣ N) :
    S .first N z q = 0 := by
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  apply sum_eq_zero
  intro t ht
  have ht' := mem_rows.mp ht
  apply ite_eq_right
  intro h
  have hqt : q ∣ t := (Nat.dvd_sub_iff_right ht'.1.le hd).mp h
  exact hp.not_dvd_one (by rw [← ht'.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hqt hd)

theorem marked_le_star (N q : ℕ) (z : ℝ) :
    S .first N z q ≤ starred N z q + (⌊z⌋₊+1:ℕ) * (Real.log N / 4) := by
  let F : ℕ → ℝ := fun n => if q ∣ N-n ∧ rough z (N-n)
    then starWeight N (starPrimes N z q) n else 0
  have hne (n : ℕ) (hn : n < N) : 0 ≤ F n := by
    unfold F
    split
    · exact star_nonneg _ hn
    · exact le_rfl
  have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
  have he : ∑ t ∈ rows .first N z, F t ≤ starred N z q :=
    sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hne _ (mem_range.mp ht)
  let s := (rows .first N z).filter (fun t : ℕ => (t:ℝ) ≤ z)
  have hcard : s.card ≤ ⌊z⌋₊+1 := by
    rw [← card_range (⌊z⌋₊+1)]
    apply card_le_card
    intro t ht
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (mem_filter.mp ht).2))
  calc
    S .first N z q ≤ (∑ t ∈ rows .first N z, F t) + ∑ _t ∈ s, Real.log N / 4 := by
      unfold S s
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨h,hp,hc,_,_,hr⟩ := mem_rows.mp ht
      by_cases hl : (t:ℝ) ≤ z
      · rw [ite_eq_left hl]
        split
        · exact (weight_first_cap ht).trans (le_add_of_nonneg_left (hne t h))
        · exact add_nonneg (hne t h) (div_nonneg (log_natCast_nonneg _) (by norm_num))
      rw [ite_eq_right hl,add_zero]
      split
      · rename_i hq
        exact le_of_eq (show weight .first N t = F t by
          unfold F
          rw [ite_eq_left ⟨hq,hr⟩, star_at_prime hp h hc (lt_of_not_ge hl) hq])
      · exact hne t h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add he (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (log_natCast_nonneg _) (by norm_num)))

theorem proper_power_base {n : ℕ} (hn : n < N) (h : IsPrimePow n) (h' : ¬ n.Prime) :
    n.minFac ≤ ⌊√N⌋₊ := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have hk' : k ≠ 1 := by rintro rfl; simp [hp] at h'
  have hle : p^2 ≤ N := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k)).trans hn.le
  rw [Nat.pow_minFac hk.ne',hp.minFac_eq]
  exact Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hle))

theorem omitted_powers (hN : 0 < N) :
    (∑ t ∈ range N, if ¬t.Prime then vonWeight N t else 0)
       ≤ (⌊√N⌋₊+1:ℕ) * (Real.log N / 4) := by
  let r := (range (⌊√N⌋₊+1)).filter Nat.Prime
  have hcard : r.card ≤ ⌊√N⌋₊ + 1 := (card_filter_le _ _).trans (by rw [card_range])
  calc
    _ ≤ ∑ p ∈ r, chainMass N p := by
      unfold chainMass
      rw [sum_comm (s:=r)]
      refine sum_le_sum fun t ht => ?_
      have hn := mem_range.mp ht
      have hne (p : ℕ) (_ : p ∈ r) : 0 ≤ if t.minFac = p then vonWeight N t else 0 :=
        ite_nonneg (von_nonneg hn) le_rfl
      split
      · rename_i hp
        by_cases ht' : IsPrimePow t
        · have hm : t.minFac ∈ r := mem_filter.mpr
            ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (proper_power_base hn ht' hp)),
              Nat.minFac_prime ht'.ne_one⟩
          exact (show vonWeight N t = (if t.minFac = t.minFac then vonWeight N t else 0)
            by simp).le.trans (single_le_sum hne hm)
        · simp [vonWeight,vonMangoldt_eq_zero_iff.mpr ht']
      · exact sum_nonneg hne
    _ ≤ ∑ _p ∈ r, Real.log N / 4 :=
      sum_le_sum fun p hp => chainMass_log hN (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem unmarked_le_row (hN : 0 < N) (hz : 53 ≤ z) :
    starred N z 1 ≤ S .first N z 1 + ((⌊√N⌋₊:ℝ)+2) * (Real.log N / 4) := by
  let E := starPrimes N z 1
  let F (n : ℕ) := if n ∈ rows .first N z then weight .first N n else 0
  let G (n : ℕ) := if n = N-1 then Real.log N / 4 else 0
  have hf : ∑ n ∈ range N, F n = S .first N z 1 := by
    have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
    simp only [F,S,one_dvd,ite_true,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have hg : ∑ n ∈ range N, G n = Real.log N / 4 := by
    simp [G,mem_range,show N-1 < N by omega]
  have hf0 (n : ℕ) : 0 ≤ F n := by
    unfold F
    split
    · exact weight_nonneg ‹_›
    · exact le_rfl
  have hg0 (n : ℕ) : 0 ≤ G n := ite_nonneg
    (div_nonneg (log_natCast_nonneg _) (by norm_num)) le_rfl
  calc
    _ ≤ ∑ n ∈ range N, (F n + (if ¬n.Prime then vonWeight N n else 0) + G n) := by
      refine sum_le_sum fun n hn => ?_
      have hn' := mem_range.mp hn
      have hne := von_nonneg hn'
      by_cases hp : n.Prime
      · simp only [hp,not_true_eq_false,ite_false,add_zero]
        split
        · rename_i hr
          by_cases hb : n ∈ E
          · rw [starWeight,hp.minFac_eq,ite_eq_left hb]
            exact add_nonneg (hf0 _) (hg0 _)
          by_cases h1 : n = N-1
          · apply (star_le_von _ hn').trans
            refine le_trans ?_ (le_add_of_nonneg_left (hf0 n))
            unfold G
            rw [ite_eq_left h1, vonWeight,vonMangoldt_apply_prime hp]
            have hlog := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n)
              (by exact_mod_cast hn'.le : (n:ℝ) ≤ N)
            linarith only [hlog,mul_le_mul_of_nonneg_left (kernel_bounds hn').2
              (log_natCast_nonneg n)]
          have hc : n.Coprime N := hp.coprime_iff_not_dvd.mpr fun hd =>
            hb (mem_union_left _ (mem_union_right _ (hp.mem_primeFactors hd hN.ne')))
          have h53 : 53 < n := by
            by_contra! hlt
            have hz' : (n:ℝ) ≤ z := le_trans (by exact_mod_cast hlt : (n:ℝ) ≤ 53) hz
            exact hb (mem_union_left _ (mem_union_left _ (mem_filter.mpr
              ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hp⟩)))
          have hrow : n ∈ rows .first N z := mem_rows.mpr
            ⟨hn',hp,hc,fun _ => h53,fun _ => by omega,hr.2⟩
          exact (star_le_von _ hn').trans ((show vonWeight N n = F n by
            unfold F
            rw [ite_eq_left hrow,von_prime hp]
            rfl).le.trans (le_add_of_nonneg_right (hg0 n)))
        · exact add_nonneg (hf0 _) (hg0 _)
      · rw [ite_eq_left hp]
        refine le_trans ?_ ((le_add_of_nonneg_left (hf0 n)).trans
          (le_add_of_nonneg_right (hg0 n)))
        split
        · exact star_le_von _ hn'
        · exact hne
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,hf,hg]
      have hv := omitted_powers hN
      push_cast at hv
      linarith only [hv]

#print axioms unmarked_le_row
#print axioms marked_le_star

end SpectralChen.Intervals.Rows.Quadratic
