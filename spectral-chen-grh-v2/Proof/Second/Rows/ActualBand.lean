import Second.Rows.ActualArithmetic

/-! Complete source bands at the physical external modulus. The
normalization is done only after the actual characteristic block is
averaged over every outer character. -/
noncomputable section
namespace Second.Rows.ActualDensity

open Finset Real
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets
open Second.Flow

/-- A direct bound for the full external-character average gives the
uniform band at the actual inner modulus. -/
theorem band_from_average {N Q d : ℕ} [NeZero Q] [NeZero d] {Z e : ℝ}
    (hN : N.Coprime Q) (hc : Q.Coprime d)
    (hsup : ∀ p, p.Prime → p ∣ Q*d → p ∈ deletedBases N Z Q)
    (havg : ∀ χ : DirichletCharacter ℂ d,
      (∑ ψ : DirichletCharacter ℂ Q,
        ‖transform N (SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z Q)) (tensor ψ χ) -
          centerTerm N (tensor ψ χ).conductor‖) ≤ (Q.totient:ℝ)*e) :
    Band N d
      (fun n => if Q ∣ N-n then SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z Q) n else 0)
      ((N:ℝ)/6/Q.totient) e := by
  intro χ
  have hφ : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  apply le_of_mul_le_mul_left _ hφ
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul]
  refine le_trans (le_of_eq (congrArg norm (Mark.hit (star_support hsup) hN hc χ).symm)) ?_
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (havg χ)
  refine sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)

theorem deletedBases_count {N Q : ℕ} {Z : ℝ} (hN : 0 < N)
    (hZ : Z ≤ log N/10) (hQ : Q.primeFactors.card ≤ 2) :
    (deletedBases N Z Q).card ≤ exp (log N/10) + 2*log N+2 := by
  have hlow : ((range (⌊exp Z⌋₊+1)).filter Nat.Prime).card ≤ ⌊exp Z⌋₊ := by
    have hs : (range (⌊exp Z⌋₊+1)).filter Nat.Prime ⊂ range (⌊exp Z⌋₊+1) := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact Nat.not_prime_zero (mem_filter.mp (h (mem_range.mpr (Nat.succ_pos _)))).2
    simpa using card_lt_card hs
  have hc : (deletedBases N Z Q).card ≤ ⌊exp Z⌋₊+N.primeFactors.card+Q.primeFactors.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right hlow _)) _)
  have hcr : ((deletedBases N Z Q).card:ℝ) ≤ (⌊exp Z⌋₊:ℝ)+(N.primeFactors.card:ℝ)+Q.primeFactors.card := by
    exact_mod_cast hc
  have h2 : (Q.primeFactors.card:ℝ) ≤ 2 := by exact_mod_cast hQ
  have h3 := prime_divisor_count hN
  have h4 := (Nat.floor_le (exp_pos Z).le).trans (exp_le_exp.mpr hZ)
  linarith only [hcr,h2,h3,h4]

theorem high_uniform_band (G : GRH) {N Q d : ℕ} [NeZero Q] [NeZero d] {Z : ℝ}
    (hN : 0 < N) (hL : 42 ≤ log N) (hZ : Z ≤ log N/10)
    (hQ : Q.primeFactors.card ≤ 2)
    (hcN : N.Coprime Q) (hc : Q.Coprime d) (hlevel : ((Q*d:ℕ):ℝ) ≤ √N)
    (hsup : ∀ p, p.Prime → p ∣ Q*d → p ∈ deletedBases N Z Q) :
    Band N d (normWeight N Z Q) 1 ((Q.totient:ℝ)/((N:ℝ)/6)*
      (√N*(eta*log ((Q*d:ℕ):ℝ)+0.601))) := by
  let E := deletedBases N Z Q
  have hE : ∀ p ∈ E, p.Prime := fun _ hp => deletedBases_prime hp
  have hcard := deletedBases_count hN hZ hQ
  apply normalize_band hN (NeZero.pos Q)
  apply band_from_average hcN hc hsup
  intro χ
  have hterm : ∀ ψ : DirichletCharacter ℂ Q,
      ‖transform N (SpectralChen.Intervals.Rows.Quadratic.starWeight N E) (tensor ψ χ) -
        centerTerm N (tensor ψ χ).conductor‖ ≤ √N*(eta*log ((Q*d:ℕ):ℝ)+0.601) :=
    fun ψ => actual_star_modulus G hL hE hcard hlevel hsup (tensor ψ χ)
  have hh := sum_le_sum (s:=univ) fun ψ _ => hterm ψ
  rw [sum_const,card_univ,char_card,nsmul_eq_mul] at hh
  exact hh

theorem outer_coprime {Q : ℕ} {Z : ℝ} (hQ : 0 < Q)
    (hbig : ∀ p ∈ Q.primeFactors, Z < log p) (p : I Z) : p.val.Coprime Q := by
  have hp := (lowPrime_spec p.property).1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h := hp.mem_primeFactors hd hQ.ne'
  exact (hbig _ h).not_ge (lowPrime_spec p.property).2.2

theorem outer_coprime_product {Q : ℕ} {Z : ℝ} (hQ : 0 < Q)
    (hbig : ∀ p ∈ Q.primeFactors, Z < log p) (A : Finset (I Z)) :
    Q.Coprime (modeList A).prod := by
  rw [modeList,prod_map_toList,Nat.coprime_prod_right_iff]
  exact fun p hp => (outer_coprime hQ hbig p).symm

theorem mode_support_deleted {N Q : ℕ} {Z : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (A : Finset (I Z)) :
    ∀ p, p.Prime → p ∣ Q*(modeList A).prod → p ∈ deletedBases N Z Q := by
  intro p hp h
  rcases hp.dvd_mul.mp h with h|h
  · exact (mem_deletedBases hN hQ hp).mpr (Or.inr (Or.inr h))
  · have hpr : ∀ p ∈ modeList A, p.Prime := fun q hq => by
      obtain ⟨q',hq',rfl⟩ := modeList_mem hq
      exact (lowPrime_spec q'.property).1
    have hm := prime_of_list_dvd hp hpr h
    obtain ⟨q,hq,rfl⟩ := modeList_mem hm
    exact (mem_deletedBases hN hQ hp).mpr (Or.inl (lowPrime_spec q.property).2.2)

/-- The actual high-range coefficient price starts at any admissible
remaining logarithmic height, for Q=1, q, q², or qr. -/
theorem high_band_price (G : GRH) {N Q : ℕ} {Z H x : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hL : 42 ≤ log N) (hZ : Z ≤ log N/10)
    (hH : log N ≤ H) (hX : log Q+x ≤ log N/2)
    (hQnum : Q.primeFactors.card ≤ 2)
    (hbig : ∀ p ∈ Q.primeFactors, Z < log p) (hcN : N.Coprime Q)
    (A : Finset (I Z)) (hA : cost (r Z) A ≤ x) :
    Band N (modeList A).prod (normWeight N Z Q) 1 (freqPrice (r Z) H eta 0.601 x A) := by
  let d := (modeList A).prod
  have hd : 0 < d := SpectralChen.Resolvent.list_primes_pos (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    exact (lowPrime_spec q.property).1)
  letI : NeZero Q := ⟨hQ.ne'⟩
  letI : NeZero d := ⟨hd.ne'⟩
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsqrt : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hlog : log ((Q*d:ℕ):ℝ) = log Q + cost (r Z) A := by
    rw [Nat.cast_mul,log_mul hq.ne' hd'.ne',cost_log]
  have hlevel : ((Q*d:ℕ):ℝ) ≤ √N := by
    rw [← log_le_log_iff (by positivity) hsqrt,log_sqrt hn.le,hlog]
    linarith
  have hb := high_uniform_band G hN hL hZ hQnum hcN (outer_coprime_product hQ hbig A) hlevel
    (mode_support_deleted hN hQ A)
  have hφ : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hE : (Q.totient:ℝ)/√N ≤ exp (-x) := by
    have h1 : (Q:ℝ) ≤ exp (-x)*√N := by
      rw [← log_le_log_iff hq (by positivity),log_mul (exp_pos _).ne' hsqrt.ne',
        log_exp,log_sqrt hn.le]
      linarith
    exact (div_le_iff₀ hsqrt).mpr (hφ.trans h1)
  have he : 0 ≤ eta*log ((Q*d:ℕ):ℝ)+0.601 := by
    unfold eta
    linarith only [log_natCast_nonneg (Q*d)]
  have he' : eta*log ((Q*d:ℕ):ℝ)+0.601 ≤ 0.601+eta*(H/2-x+cost (r Z) A) := by
    rw [hlog]
    unfold eta
    linarith
  have hnorm : (Q.totient:ℝ)/((N:ℝ)/6)*√N = 6*((Q.totient:ℝ)/√N) := by
    field_simp [hn.ne',hsqrt.ne']
    rw [sq_sqrt hn.le]
  change Band N d (normWeight N Z Q) 1 _ at hb ⊢
  apply hb.widen
  unfold freqPrice
  rw [← mul_assoc,hnorm]
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ (6:ℝ) by norm_num)
  exact mul_le_mul hE' he' he (by positivity)

end Second.Rows.ActualDensity

