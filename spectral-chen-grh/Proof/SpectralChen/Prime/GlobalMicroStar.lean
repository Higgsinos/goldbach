import SpectralChen.Prime.GlobalStarRows

/-! Each proper prime power belongs to a unique chain. In the short
windows we pay only for prime bases and keep the small first-coordinate
exception separate from the starred marks. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset ArithmeticFunction
open scoped Classical
variable {N : ℕ} {z : ℝ}

theorem marked_short (N q : ℕ) (hz : z ≤ 53) :
    S .first N z q ≤ starred N z q := by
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
  apply le_trans _ he
  apply sum_le_sum
  intro t ht
  obtain ⟨h,hp,hc,hl,_,hr⟩ := mem_rows.mp ht
  have hh : z < (t:ℝ) := hz.trans_lt (by exact_mod_cast hl rfl)
  split
  · rename_i hq
    unfold F
    rw [ite_eq_left ⟨hq,hr⟩, star_at_prime hp h hc hh hq]
  · exact hne t h

def shortPrimes (m : ℕ) := ((range (m+1)).filter Nat.Prime).card

theorem omitted_by_primes (hN : 0 < N) :
    (∑ t ∈ range N, if ¬t.Prime then vonWeight N t else 0)
       ≤ (shortPrimes ⌊√N⌋₊:ℝ) * (Real.log N / 4) := by
  let r := (range (⌊√N⌋₊+1)).filter Nat.Prime
  have hcard : r.card ≤ shortPrimes ⌊√N⌋₊ := le_rfl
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

theorem unmarked_short (hN : 0 < N) :
    starred N z 1 ≤ S .first N z 1 + ((shortPrimes ⌊√N⌋₊:ℝ)+55) * (Real.log N / 4) := by
  let E := starPrimes N z 1
  let F (n : ℕ) := if n ∈ rows .first N z then weight .first N n else 0
  let G (n : ℕ) := if n = N-1 ∨ n ≤ 53 then Real.log N / 4 else 0
  have hf : ∑ n ∈ range N, F n = S .first N z 1 := by
    have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
    simp only [F,S,one_dvd,ite_true,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have hg : ∑ n ∈ range N, G n ≤ 55 * (Real.log N / 4) := by
    have hsub : (range N).filter (fun n => n=N-1 ∨ n ≤ 53) ⊆ insert (N-1) (range 54) := by
      intro n hn
      simp only [mem_filter,mem_insert,mem_range] at *
      omega
    have hcard := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_range] at hcard
    unfold G
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (div_nonneg (log_natCast_nonneg _) (by norm_num))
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
          by_cases h1 : n = N-1 ∨ n ≤ 53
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
          have h53 : 53 < n := by omega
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
      rw [sum_add_distrib,sum_add_distrib,hf]
      have hv := omitted_by_primes hN
      push_cast at hv
      linarith only [hv,hg]


theorem unmarked_all (hN : 0 < N) :
    starred N z 1 ≤ S .first N z 1 + (√N + 56) * (Real.log N / 4) := by
  have h : (shortPrimes ⌊√N⌋₊:ℝ) ≤ √N+1 := by
    have hu : shortPrimes ⌊√N⌋₊ ≤ ⌊√N⌋₊+1 := (card_filter_le _ _).trans (by rw [card_range])
    have hv := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast at hv
    linarith only [hv,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  exact (unmarked_short hN).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [h])
      (div_nonneg (log_natCast_nonneg _) (by norm_num))))

#print axioms unmarked_short
#print axioms marked_short
end SpectralChen.Intervals.Rows.Quadratic
