import SpectralChen.Reflection.GlobalOrderedEarlyCost
/-! Spectral bounds for the true hit at a prime mark or its square. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets Local
open scoped Classical
set_option maxHeartbeats 1800000
variable {N q Q d : ℕ} [NeZero Q] [NeZero d] {z : ℝ}

omit [NeZero Q] [NeZero d] in
theorem facts (hl : 14 ≤ log N) (hp : q.Prime) (hb : 11 ≤ q)
    (he : Q=q ∨ Q=q^2)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    16 ≤ (N:ℝ) ∧ q ≤ Q ∧ q-1 ≤ Q.totient ∧ (∀ n ∈ tiny, n.Coprime Q) ∧
    (∀ p, Nat.Prime p → p ∣ Q*d → p ∈ starPrimes N z q) := by
  have hn : 0 < N := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have ht := add_one_le_exp (log N)
  have ht' := add_one_le_exp (log N/2)
  have hu' : exp (log N/2)^2 = N := by rw [pow_two,←exp_add,add_halves,exp_log (by positivity)]
  rw [exp_log (by positivity)] at ht
  refine ⟨by nlinarith only [hl,ht',hu'],?_,?_,?_,?_⟩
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

theorem band_early (g : GRH) (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hp : q.Prime) (hb : 11 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.205)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 14 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 2.39 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 11)
      (le_trans (by exact_mod_cast hb : (11:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 11) 111
    norm_num at ht
    linarith only [ht]
  refine Early.band (K:=0.45) g hm (early_cost hl hu hz (hqd.trans h)) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (10:ℝ) ≤ Q.totient := by exact_mod_cast (show 10 ≤ Q.totient by omega)
  linarith only [hφ']

end SpectralChen.Intervals.Rows.Quadratic.Mark.Early

namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
variable {N q b : ℕ} {z : ℝ}

theorem marked (g : GRH) (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hp : b.Prime) (hb : 11 ≤ b) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Uniform N q b z (-0.205) := by
  have hq : b ≤ q := by
    rcases he with h|h <;> rw [h]
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have : NeZero q := ⟨by omega⟩
  have hlq : 1 ≤ log q := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 11)
      (show 11 ≤ (q:ℝ) by exact_mod_cast hb.trans hq))
    rw [← exp_le_exp,exp_log (by norm_num)]
    linarith only [exp_one_lt_d9]
  refine ⟨by unfold eta; linarith only [hlq],?_⟩
  intro d hd hc hx hdel
  exact Mark.Early.band_early g hl hu hz hp hb he hc hN hx hdel

theorem plain (G : GRH)
    (hL : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11) (hn : 0 < N) :
    Uniform N 1 1 z 0.558 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ h he
  rw [one_mul] at h
  suffices hx :
    Band N d (starWeight N (starPrimes N z 1)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.558)) by
    rw [show weights N 1 1 z = starWeight N (starPrimes N z 1) by ext n; simp [weights]]
    simpa using hx
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have h₀ := Mark.Early.early_cost (q:=1) hL hu hz
    (by simpa using Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hn))
    hf χ.primitiveCharacter
  have hstar := G.quadratic hn χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z 1) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.558) := by
    rw [← sub_add_sub_cancel _ (Q N χ.primitiveCharacter) (centerTerm N χ.conductor)]
    apply (norm_add_le _ _).trans
    apply le_trans (b:= √N * (C χ.conductor + 0.02))
    · unfold Mark.tail at h₀
      linarith only [h₀,hstar]

    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

end SpectralChen.Resolvent.Finite.Early
