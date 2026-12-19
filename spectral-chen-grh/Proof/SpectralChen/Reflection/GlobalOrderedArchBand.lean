import SpectralChen.Reflection.GlobalOrderedArchHit
/-! Spectral bounds for the true hit at a prime mark or its square. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark
open Real Finset SignedReflection.Targets Local
open scoped Classical
set_option maxHeartbeats 1800000
variable {N q Q d : ℕ} [NeZero Q] [NeZero d] {z : ℝ}

omit [NeZero Q] [NeZero d] in
theorem facts (hl : 21 ≤ log N) (hp : q.Prime) (hb : 13 ≤ q)
    (he : Q=q ∨ Q=q^2)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    16 ≤ (N:ℝ) ∧ q ≤ Q ∧ q-1 ≤ Q.totient ∧ (∀ n ∈ small, n.Coprime Q) ∧
    (∀ p, Nat.Prime p → p ∣ Q*d → p ∈ starPrimes N z q) := by
  have hn : 0 < N := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have ht := add_one_le_exp (log N)
  rw [exp_log (by positivity)] at ht
  refine ⟨by linarith only [hl,ht],?_,?_,?_,?_⟩
  · rcases he with rfl|rfl
    · exact le_rfl
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  · rcases he with rfl|rfl
    · exact (Nat.totient_prime hp).ge
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
    exact Nat.le_mul_of_pos_left _ hp.pos
  · intro n h
    obtain ⟨ha,hb'⟩ := mem_Icc.mp h
    have hc := (hp.coprime_iff_not_dvd.mpr (show ¬q∣n from
      fun hh => (show n < q by omega).not_ge (Nat.le_of_dvd (by omega) hh))).symm
    rcases he with he|he <;> rw [he]
    · exact hc
    exact hc.pow_right _
  intro p hpr h
  rcases hpr.dvd_mul.mp h with h|h
  · have hq : p ∣ q := by
      rcases he with he|he <;> rw [he] at h
      · exact h
      exact hpr.dvd_of_dvd_pow h
    exact (mem_starPrimes hn).mpr ⟨hpr,Or.inr (Or.inr
      ((Nat.dvd_prime hp).mp hq |>.resolve_left hpr.ne_one))⟩
  exact hd p hpr h

theorem band_micro (g : GRH) (hl : 21 ≤ log N) (hu : log N ≤ 43) (hz : z ≤ 240)
    (hp : q.Prime) (hb : 13 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.207)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 21 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 2.5 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 13)
      (le_trans (by exact_mod_cast hb : (13:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 13) 118
    norm_num at ht
    linarith only [ht]
  refine band (K:=0.42) g hm (micro_cost hl hu hz (hqd.trans h)) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (12:ℝ) ≤ Q.totient := by exact_mod_cast (show 12 ≤ Q.totient by omega)
  linarith only [hφ']

theorem band_high (g : GRH) (hl : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (hp : q.Prime) (hb : 59 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.27)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 21 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 4 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 59)
      (le_trans (by exact_mod_cast hb : (59:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 59) 188
    norm_num at ht
    linarith only [ht]
  refine band (K:=0.1) g hm (high_cost hl hz q) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (58:ℝ) ≤ Q.totient := by exact_mod_cast (show 58 ≤ Q.totient by omega)
  linarith only [hφ']

end SpectralChen.Intervals.Rows.Quadratic.Mark
