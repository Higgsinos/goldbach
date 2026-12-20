import Second.Early.Source

/-! The concrete plain and marked source constants for all short cells. -/
noncomputable section
namespace Second.Early

open Finset Real
open scoped Classical
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Intervals.Rows.Quadratic.Mark
open Second.Rows.ActualDensity
open Second.Flow

/-- Plain primitive readout with an arbitrary deleted chain allowance. -/
theorem plain_cost_band (G : GRH) {N d : ℕ} [NeZero d] {Z e c : ℝ}
    (hN : 0 < N) (hcost : CostSet N (deletedBases N Z 1) e)
    (hlevel : (d:ℝ) ≤ √N) (hC : 0.5375+e ≤ c)
    (hsup : ∀ p, p.Prime → p ∣ d → p ∈ deletedBases N Z 1) :
    Band N d (normWeight N Z 1) 1 (((1:ℕ).totient:ℝ)/((N:ℝ)/6)*(√N*(eta*log d+c))) := by
  apply normalize_band hN (by norm_num : 0 < (1:ℕ))
  intro χ
  have hf : 0 < χ.conductor := by exact Nat.pos_of_ne_zero χ.conductor_ne_zero
  letI : NeZero χ.conductor := ⟨hf.ne'⟩
  have hlev : (χ.conductor:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hlog := log_le_log (by exact_mod_cast hf : (0:ℝ)<χ.conductor) hlev
  have he : (fun t => if 1 ∣ N-t then
      SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z 1) t else 0) =
      SpectralChen.Intervals.Rows.Quadratic.starWeight N (deletedBases N Z 1) := by ext t; simp
  rw [he,induced_star hsup]
  have hquad := G.quadratic hN χ.primitiveCharacter_isPrimitive
  have hcost' := hcost (hlev.trans hlevel) χ.primitiveCharacter
  have hb : ‖starQ N (deletedBases N Z 1) χ.primitiveCharacter-centerTerm N χ.conductor‖ ≤
      √N*(eta*log d+c) := by
    rw [← sub_add_sub_cancel _ (Q N χ.primitiveCharacter) (centerTerm N χ.conductor)]
    apply (norm_add_le _ _).trans
    have hsum : ‖starQ N (deletedBases N Z 1) χ.primitiveCharacter-Q N χ.primitiveCharacter‖ +
        ‖Q N χ.primitiveCharacter-centerTerm N χ.conductor‖ ≤ √N*(C χ.conductor+e) := by
      unfold tail at hcost'
      linarith only [hcost',hquad]
    apply hsum.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C delta eta
    split <;> linarith only [hC,hlog]
  simp only [centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one,one_div,
    Nat.totient_one,Nat.cast_one,div_one] at hb
  by_cases hχ : χ=1 <;> simpa [hχ] using hb

theorem marked_cost_band (G : GRH) {N m d : ℕ} [NeZero m] [NeZero d] {Z e K B S : ℝ}
    (hN : 16 ≤ (N:ℝ)) (ht : CostSet N (deletedBases N Z m) e)
    (hcN : N.Coprime m) (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, p.Prime → p ∣ m*d → p ∈ deletedBases N Z m)
    (hk : 1.06 ≤ eta*log ((m*d:ℕ):ℝ)+K) (hk₀ : 0 ≤ K)
    (hb : K ≤ (S*(100/193)-e-B)*m.totient)
    (hfee : ∀ χ : DirichletCharacter ℂ d,
      (∑ ψ : DirichletCharacter ℂ m,fee (induced ψ χ)) ≤ -S*m.totient) :
    Band N d (normWeight N Z m) 1 ((m.totient:ℝ)/((N:ℝ)/6)*
      (√N*(eta*log ((m*d:ℕ):ℝ)-B))) := by
  apply normalize_band (by exact_mod_cast (show 0 < (N:ℝ) by linarith)) (NeZero.pos m)
  apply band_from_average hcN hc he
  exact averaged_cost G hN ht hc h he hk hk₀ hb hfee

/-- The early marked constants include all external characters even at
a product mark; the same small coefficients cancel for either sign. -/
theorem early_marked (G : GRH) {N m d : ℕ} [NeZero m] [NeZero d] {Z : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 14 ≤ log N) (hH : log N ≤ 21)
    (hz : exp Z < 11) (hm : 11 ≤ m) (hphi : 10 ≤ m.totient)
    (hsmall : ∀ n ∈ Mark.Early.tiny, n.Coprime m)
    (hcN : N.Coprime m) (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, p.Prime → p ∣ m*d → p ∈ deletedBases N Z m) :
    Band N d (normWeight N Z m) 1 ((m.totient:ℝ)/((N:ℝ)/6)*
      (√N*(eta*log ((m*d:ℕ):ℝ)-0.205))) := by
  have hN' : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hmd : m ≤ m*d := Nat.le_mul_of_pos_right _ (NeZero.pos d)
  have hmd' : (m:ℝ) ≤ (m*d:ℕ) := by exact_mod_cast hmd
  have hlog : 2.39 ≤ log ((m*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<11)
      ((show (11:ℝ) ≤ m by exact_mod_cast hm).trans hmd'))
    have hll := log_lower (by norm_num : (0:ℝ)<11) 111
    norm_num at hll
    linarith only [hll]
  have hφ : (10:ℝ) ≤ m.totient := by exact_mod_cast hphi
  refine marked_cost_band G hN (cost_early hN' (NeZero.pos m) hL hH hz (hmd'.trans h))
    hcN hc h he (K:=0.45) (B:=0.205) (S:=0.5235) ?_ (by norm_num) ?_ ?_
  · unfold eta
    linarith only [hlog]
  · linarith only [hφ]
  · intro χ
    exact Mark.Early.fee_sum χ hm hsmall

theorem micro_marked (G : GRH) {N m d : ℕ} [NeZero m] [NeZero d] {Z : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 21 ≤ log N) (hH : log N ≤ 43)
    (hz : exp Z ≤ 240) (hm : 13 ≤ m) (hphi : 12 ≤ m.totient)
    (hsmall : ∀ n ∈ Mark.small, n.Coprime m)
    (hcN : N.Coprime m) (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, p.Prime → p ∣ m*d → p ∈ deletedBases N Z m) :
    Band N d (normWeight N Z m) 1 ((m.totient:ℝ)/((N:ℝ)/6)*
      (√N*(eta*log ((m*d:ℕ):ℝ)-0.207))) := by
  have hN' : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hmd : m ≤ m*d := Nat.le_mul_of_pos_right _ (NeZero.pos d)
  have hmd' : (m:ℝ) ≤ (m*d:ℕ) := by exact_mod_cast hmd
  have hlog : 2.5 ≤ log ((m*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<13)
      ((show (13:ℝ) ≤ m by exact_mod_cast hm).trans hmd'))
    have hll := log_lower (by norm_num : (0:ℝ)<13) 118
    norm_num at hll
    linarith only [hll]
  have hφ : (12:ℝ) ≤ m.totient := by exact_mod_cast hphi
  refine marked_cost_band G hN (cost_micro hN' (NeZero.pos m) hL hH hz (hmd'.trans h))
    hcN hc h he (K:=0.42) (B:=0.207) (S:=0.5305) ?_ (by norm_num) ?_ ?_
  · unfold eta
    linarith only [hlog]
  · linarith only [hφ]
  · intro χ
    exact Mark.fee_sum χ hm hsmall

theorem high_short_marked (G : GRH) {N m d : ℕ} [NeZero m] [NeZero d] {Z : ℝ}
    (hN : 16 ≤ (N:ℝ)) (hL : 42 ≤ log N) (hz : Z ≤ log N/10)
    (hm : 59 ≤ m) (hphi : 58 ≤ m.totient) (hmnum : m.primeFactors.card ≤ 2)
    (hsmall : ∀ n ∈ Mark.small, n.Coprime m)
    (hcN : N.Coprime m) (hc : m.Coprime d) (h : ((m*d:ℕ):ℝ) ≤ √N)
    (he : ∀ p, p.Prime → p ∣ m*d → p ∈ deletedBases N Z m) :
    Band N d (normWeight N Z m) 1 ((m.totient:ℝ)/((N:ℝ)/6)*
      (√N*(eta*log ((m*d:ℕ):ℝ)-0.265))) := by
  have hN' : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hmd : m ≤ m*d := Nat.le_mul_of_pos_right _ (NeZero.pos d)
  have hmd' : (m:ℝ) ≤ (m*d:ℕ) := by exact_mod_cast hmd
  have hlog : 4 ≤ log ((m*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<59)
      ((show (59:ℝ) ≤ m by exact_mod_cast hm).trans hmd'))
    have hll := log_lower (by norm_num : (0:ℝ)<59) 188
    norm_num at hll
    linarith only [hll]
  have hφ : (58:ℝ) ≤ m.totient := by exact_mod_cast hphi
  refine marked_cost_band G hN (cost_high hN' hL hz hmnum)
    hcN hc h he (K:=0.45) (B:=0.265) (S:=0.5305) ?_ (by norm_num) ?_ ?_
  · unfold eta
    linarith only [hlog]
  · linarith only [hφ]
  · intro χ
    exact Mark.fee_sum χ (by omega) hsmall

/-- Using the exact external totient ratio on the initial spectral
budget is important in the smallest cells. -/
theorem band_height {N Q : ℕ} {Z H x c : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hH : log Q ≤ H/2-x) (hX : log Q+x ≤ log N/2)
    (A : Finset (I Z))
    (hb : Band N (modeList A).prod (normWeight N Z Q) 1
      ((Q.totient:ℝ)/((N:ℝ)/6)*(√N*(eta*log ((Q*(modeList A).prod:ℕ):ℝ)+c)))) :
    Band N (modeList A).prod (normWeight N Z Q) 1
      (((Q.totient:ℝ)/Q)*freqPrice (r Z) H eta c x A) := by
  let d := (modeList A).prod
  have hd : 0 < d := SpectralChen.Resolvent.list_primes_pos (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    exact (lowPrime_spec q.property).1)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsqrt : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hlog : log ((Q*d:ℕ):ℝ) = log Q+cost (r Z) A := by
    rw [Nat.cast_mul,log_mul hq.ne' hd'.ne',cost_log]
  have hE : (Q:ℝ)/√N ≤ exp (-x) := by
    apply (div_le_iff₀ hsqrt).2
    rw [← log_le_log_iff hq (by positivity),log_mul (exp_pos _).ne' hsqrt.ne',
      log_exp,log_sqrt hn.le]
    linarith
  have hφ : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hβ : 0 ≤ (Q.totient:ℝ)/Q := by positivity
  have he : 0 ≤ eta*log ((Q*d:ℕ):ℝ)+c := by
    have h := (norm_nonneg _).trans (hb 1)
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity : 0 < (Q.totient:ℝ)/((N:ℝ)/6))) hsqrt
  have he' : eta*log ((Q*d:ℕ):ℝ)+c ≤ c+eta*(H/2-x+cost (r Z) A) := by
    rw [hlog]
    unfold eta
    linarith
  have hnorm : (Q.totient:ℝ)/((N:ℝ)/6)*√N = ((Q.totient:ℝ)/Q)*(6*((Q:ℝ)/√N)) := by
    field_simp [hn.ne',hq.ne',hsqrt.ne']
    rw [sq_sqrt hn.le]
  change Band N d (normWeight N Z Q) 1 _ at hb ⊢
  apply hb.widen
  unfold freqPrice
  rw [← mul_assoc,hnorm,mul_assoc]
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ (6:ℝ) by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hE' he' he (by positivity)) hβ

end Second.Early


