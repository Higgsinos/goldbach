import Second.Rows.ActualBand
import Second.Rows.Activation
import Second.Flow.InfiniteRoot
import Chen.Estimates.Common.ReciprocalProduct

namespace Second.Flow

open Finset Real
open Second.Rows.ActualDensity
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets
open scoped Classical
noncomputable section

lemma actual_r_ge_one (Z : ℝ) (p : I Z) : 1 ≤ r Z p := by
  have h : (3:ℝ) ≤ p.val := by exact_mod_cast (lowPrime_spec p.property).2.1
  unfold r
  linarith

lemma actual_card_bound (Z : ℝ) : (Fintype.card (I Z):ℝ) ≤ exp Z := by
  have hcard : (lowPrimes Z).card ≤ ⌊exp Z⌋₊ := by
    have hs : lowPrimes Z ⊂ range (⌊exp Z⌋₊+1) := by
      unfold lowPrimes
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (Nat.not_prime_zero (mem_filter.mp (h (mem_range.mpr (Nat.succ_pos _)))).2.1)
    simpa using card_lt_card hs
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (exp_pos _).le)

lemma actual_weight_product (Z : ℝ) (A : Finset (I Z)) :
    (∏ p ∈ A, weight (r Z) p false) = SignedReflection.Reciprocal.Clock.W (A.image Subtype.val) := by
  unfold SignedReflection.Reciprocal.Clock.W
  rw [Finset.prod_image (fun x _ y _ h => Subtype.val_injective h)]
  apply Finset.prod_congr rfl
  intro p _
  have h1 : (p.val:ℝ)-1 ≠ 0 := ne_of_gt (by linarith [actual_r_ge_one Z p,show r Z p=(p.val:ℝ)-2 from rfl])
  simp only [weight,r,Bool.false_eq_true,ite_false]
  rw [show 1+((p.val:ℝ)-2)=(p.val:ℝ)-1 by ring]
  field_simp [h1]
  ring

lemma actual_vacant_eq_W (Z : ℝ) : vacant (r Z) ∅ = SignedReflection.Reciprocal.Clock.W (lowPrimes Z) := by
  have h : (Finset.univ : Finset (I Z)).image Subtype.val = lowPrimes Z := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    · intro hp
      exact Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩
  simpa only [vacant,Finset.sdiff_empty,h] using actual_weight_product Z (Finset.univ : Finset (I Z))

lemma actual_v_lower (G : GRH) {Z : ℝ} (hZ : 15 ≤ Z) :
    (738/1000:ℝ)/Z ≤ vacant (r Z) ∅ := by
  rw [actual_vacant_eq_W]
  have h := SignedReflection.Reciprocal.Product.lower G hZ (lowPrimes Z) (by
    intro p hp
    have h := lowPrime_spec hp
    exact ⟨h.1,h.2.1,(log_le_iff_le_exp (by exact_mod_cast h.1.pos)).mp h.2.2⟩)
  rw [div_le_iff₀ (by linarith)]
  linarith only [h]

lemma actual_active_v_lower (N : ℕ) (Z : ℝ) : vacant (r Z) ∅ ≤ activeSurvival N Z := by
  rw [survival_factor]
  apply mul_le_of_le_one_right (activeSurvival_pos N Z).le
  unfold virtualSurvival
  apply Finset.prod_le_one₀
  · intro p _
    split
    · norm_num
    · exact (local_weight_pos _ _ (r_pos Z p) false).le
  · intro p _
    split
    · norm_num
    · exact weight_false_le_one _ _ (r_pos Z p)

lemma actual_cap_from_v {N Q : ℕ} {Z D v : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (hbig : ∀ p ∈ Q.primeFactors, Z < log p) (hv : 0 < v) (hv' : v ≤ vacant (r Z) ∅)
    (hD : (3/2:ℝ)*log N/v ≤ D) (s : State (I Z)) : actual N Z Q s ≤ D := by
  have hc := outer_coprime_product hQ hbig (hitSet N Z s)
  change Q.Coprime (hitMod N Z s) at hc
  have h := actual_cap hN hQ s hc
  exact h.trans ((div_le_div_of_nonneg_left (by positivity [log_natCast_nonneg N]) hv
    (hv'.trans (actual_active_v_lower N Z))).trans hD)

/-- The infinite-window primitive coefficient box at the actual external
modulus, with an allowance k up to .004 L. -/
theorem actual_infinite_box (G : GRH) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hL : 4600 ≤ log N) {Z k v : ℝ} (hZ : Z ≤ log N/10)
    (hk : k ≤ (4/1000:ℝ)*log N) (hx : 0 ≤ (496/1000:ℝ)*log N-log Q)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p ∈ Q.primeFactors, Z < log p)
    (hcN : N.Coprime Q) (hv : 0 < v) (hv' : v ≤ vacant (r Z) ∅)
    (hcap : (3/2:ℝ)*log N/v ≤ (log N)^2) :
    InfiniteFeasible (r Z) (log N) k ((log N)^2) ((496/1000:ℝ)*log N-log Q) 1 (actual N Z Q) := by
  refine ⟨fun s => ⟨actual_nonneg N Z Q s,actual_cap_from_v hN hQ hbig hv hv' hcap s⟩,?_⟩
  intro _ A hA
  let d := (modeList A).prod
  let x := (496/1000:ℝ)*log N-log Q
  have hd : 0 < d := SpectralChen.Resolvent.list_primes_pos (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := modeList_mem hp
    exact (lowPrime_spec q.property).1)
  letI : NeZero Q := ⟨hQ.ne'⟩
  letI : NeZero d := ⟨hd.ne'⟩
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsqrt : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hlog : log ((Q*d:ℕ):ℝ) = log Q+cost (r Z) A := by rw [Nat.cast_mul,log_mul hq.ne' hd'.ne',cost_log]
  have hlevel : ((Q*d:ℕ):ℝ) ≤ √N := by
    rw [←log_le_log_iff (by positivity) hsqrt,log_sqrt hn.le,hlog]
    linarith
  have hb := high_uniform_band G hN (by linarith : 42 ≤ log N) hZ hQnum hcN
    (outer_coprime_product hQ hbig A) hlevel (mode_support_deleted hN hQ A)
  have hφ : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hE : (Q.totient:ℝ)/√N ≤ exp (-(4/1000:ℝ)*log N-x) := by
    have h1 : (Q:ℝ) ≤ exp (-(4/1000:ℝ)*log N-x)*√N := by
      rw [←log_le_log_iff hq (by positivity),log_mul (exp_pos _).ne' hsqrt.ne',log_exp,log_sqrt hn.le]
      unfold x
      ring_nf
      exact le_rfl
    exact (div_le_iff₀ hsqrt).mpr (hφ.trans h1)
  have he : 0 ≤ eta*log ((Q*d:ℕ):ℝ)+0.601 := by unfold eta; linarith only [log_natCast_nonneg (Q*d)]
  have hnorm : (Q.totient:ℝ)/((N:ℝ)/6)*√N = 6*((Q.totient:ℝ)/√N) := by
    field_simp [hn.ne',hsqrt.ne']
    rw [sq_sqrt hn.le]
  have hpriceEq : eta*log ((Q*d:ℕ):ℝ)+0.601 = 601/1000+(50/193:ℝ)*((496/1000)*log N-x+cost (r Z) A) := by
    unfold eta x
    rw [hlog]
    ring
  have hband : Band N d (normWeight N Z Q) 1 (infinitePrice (r Z) (log N) x A) := by
    apply hb.widen
    unfold infinitePrice
    rw [←mul_assoc,hnorm,hpriceEq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) (by rw [←hpriceEq]; exact he)
  rw [one_mul]
  apply coeff_price A _ (fun _ => hband) (normWeight_support N Z Q A)
  unfold infinitePrice
  rw [←hpriceEq]
  positivity

/-- Actual compact coefficient box at arbitrary reachable ordinary height. -/
theorem actual_compact_box (G : GRH) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {Z H x : ℝ} (hZ : Z ≤ log N/10) (hH : log N ≤ H)
    (hX : log Q+x ≤ log N/2) (hQnum : Q.primeFactors.card ≤ 2)
    (hbig : ∀ p ∈ Q.primeFactors, Z < log p) (hcN : N.Coprime Q)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (hH' : H ≤ 4600) :
    Feasible (r Z) H eta 0.601 10000000 x 1 (actual N Z Q) := by
  apply feasible_of_bands
  · exact actual_cap_from_v hN hQ hbig (by norm_num) hv (by linarith)
  · intro A hA
    unfold freqPrice eta
    have hcost : 0 ≤ cost (r Z) A := cost_nonneg _ (r_pos Z) A
    have hx : x ≤ H/2 := by linarith [log_natCast_nonneg Q]
    positivity [show 0 ≤ H/2-x+cost (r Z) A by linarith]
  · intro A hA _
    rw [one_mul]
    exact high_band_price G hN hQ hL hZ hH hX hQnum hbig hcN A hA
  · exact normWeight_support N Z Q

end
end Second.Flow
