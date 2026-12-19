import SpectralChen.Prime.GlobalStarChain

/-! The extra 0.001 in the quadratic spectral estimate absorbs both
the explicit-formula remainder and the deleted chains, for log N ≥ 42. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset Real

variable {N q p f : ℕ} {z : ℝ}

/-- Taking q = 1 omits the optional extra prime. -/
def starPrimes (N : ℕ) (z : ℝ) (q : ℕ) : Finset ℕ :=
  ((range (⌊z⌋₊ + 1)).filter Nat.Prime ∪ N.primeFactors) ∪
    ({q} : Finset ℕ).filter Nat.Prime

theorem mem_starPrimes (hn : 0 < N) :
    p ∈ starPrimes N z q ↔ Nat.Prime p ∧ ((p:ℝ) ≤ z ∨ p ∣ N ∨ p = q) := by
  have hiff (hp : Nat.Prime p) : p < ⌊z⌋₊ + 1 ↔ (p:ℝ) ≤ z := by
    rw [Nat.lt_succ_iff]
    constructor
    · intro h
      have hz : 0 ≤ z := by
        by_contra! hz
        rw [Nat.floor_of_nonpos hz.le] at h
        exact hp.pos.not_ge h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)
    · exact Nat.le_floor
  simp only [starPrimes, mem_union, mem_filter, mem_range, Nat.mem_primeFactors,
    hn.ne', ne_eq, not_false_eq_true, and_true, mem_singleton]
  by_cases hp : Nat.Prime p
  · rw [hiff hp]
    tauto
  · simp [hp]

theorem prime_divisor_count (hn : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2*log N := by
  have hprod : (2:ℕ)^N.primeFactors.card ≤ N := calc
    _ = ∏ _p ∈ N.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p := by
      exact prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ N := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h := log_le_log (by positivity : (0:ℝ) < 2^N.primeFactors.card)
    (by exact_mod_cast hprod : (2:ℝ)^N.primeFactors.card ≤ N)
  rw [log_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by
    linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) N.primeFactors.card)]

theorem starPrimes_card (N : ℕ) (z : ℝ) (q : ℕ) :
    (starPrimes N z q).card ≤ ⌊z⌋₊ + N.primeFactors.card + 1 := by
  have h : ((range (⌊z⌋₊ + 1)).filter Nat.Prime).card ≤ ⌊z⌋₊ := by
    have hs : (range (⌊z⌋₊ + 1)).filter Nat.Prime ⊂ range (⌊z⌋₊ + 1) := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact Nat.not_prime_zero (mem_filter.mp (h (mem_range.mpr (Nat.succ_pos _)))).2
    simpa using card_lt_card hs
  have h' : (({q} : Finset ℕ).filter Nat.Prime).card ≤ 1 := by
    simpa using card_filter_le ({q} : Finset ℕ) Nat.Prime
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right h _)) h')

private lemma exp_margin {L : ℝ} (hL : 42 ≤ L) :
    134 * exp (L/5) ≤ 0.001 * exp (L/2) := by
  have h : (134000:ℝ) ≤ exp (3*L/10) := calc
    _ ≤ (2.7:ℝ)^12 := by norm_num
    _ ≤ (exp 1)^12 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(12:ℕ) * 1) := (exp_nat_mul 1 12).symm
    _ ≤ exp (3*L/10) := exp_le_exp.mpr (by norm_num; linarith)
  rw [show L/2 = 3*L/10 + L/5 by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (L/5)).le]

private lemma cost_arithmetic {L a b r : ℝ} (hL : 42 ≤ L)
    (ha : a ≤ exp (L/10) + 2*L + 1) (hb : 0 ≤ b) (hb' : b ≤ L/2) (hr : r ≤ 1) :
    a * L / 4 + (1/2 + (b+70) * r) ≤ 0.001 * exp (L/2) := by
  let x := exp (L/10)
  have hx : 1 ≤ x := one_le_exp_iff.mpr (by linarith)
  have hl : L ≤ 10*x := by
    unfold x
    linarith only [add_one_le_exp (L/10)]
  have ha' : a ≤ 23*x := by
    change a ≤ x + 2*L + 1 at ha
    linarith only [ha,hx,hl]
  have hxl : x ≤ x*x := by nlinarith only [hx]
  apply le_trans _ (exp_margin hL)
  rw [show L/5 = L/10+L/10 by ring, exp_add]
  change _ ≤ 134 * (x*x)
  have hc : a * L ≤ 23*x * (10*x) := mul_le_mul ha' hl (by linarith) (by linarith)
  have hd : (b+70) * r ≤ (b+70) * 1 := mul_le_mul_of_nonneg_left hr (by linarith)
  linarith only [hc, hd, hb', hl, hx, hxl]

theorem star_cost_budget [NeZero f] (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (q : ℕ) (hf : (f:ℝ) ≤ √N) :
    (starPrimes N z q).card * log N / 4 +
      (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ))) ≤ 0.001 * √N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hf' := log_le_log (by exact_mod_cast NeZero.pos f : (0:ℝ) < f) hf
  rw [log_sqrt hn'.le] at hf'
  have hcard : ((starPrimes N z q).card : ℝ) ≤ (⌊z⌋₊:ℝ) + N.primeFactors.card + 1 :=
    by exact_mod_cast starPrimes_card N z q
  have hflo : (⌊z⌋₊:ℝ) ≤ exp (log N/10) :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (exp_pos _).le)
  have hsq : √(N:ℝ) = exp (log N / 2) := by
    rw [← log_sqrt hn'.le, exp_log (sqrt_pos.2 hn')]
  rw [hsq]
  apply cost_arithmetic hL (by linarith only [hcard,hflo,prime_divisor_count hn])
    (log_natCast_nonneg f) hf'
  rw [rpow_def_of_pos hn']
  exact exp_le_one_iff.mpr (by linarith only [hL])

theorem star_budget [NeZero f] (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (q : ℕ) (hf : (f:ℝ) ≤ √N) (χ : DirichletCharacter ℂ f) {A : ℝ}
    (h : ‖Q N χ - centerTerm N f‖ ≤ √N * A + (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ)))) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (A + 0.001) := by
  have hn : 0 < N := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have he : ∀ p ∈ starPrimes N z q, Nat.Prime p :=
    fun _ hp => ((mem_starPrimes hn).mp hp).1
  rw [← sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  apply le_trans (norm_add_le _ _)
  linarith only [h, star_cost_budget hL hz q hf, starQ_log hn he χ]

#print axioms star_budget
#print axioms starQ_geometric
end SpectralChen.Intervals.Rows.Quadratic
