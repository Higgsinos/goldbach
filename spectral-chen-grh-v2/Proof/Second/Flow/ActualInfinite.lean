import Second.Flow.ActualClock
import Second.Rows.ActivationRead

namespace Second.Flow

open Finset Real
open Second.Rows
open Second.Rows.ActualDensity
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent (start points)
open scoped Classical
set_option maxHeartbeats 800000
noncomputable section

def infiniteZ (N : ℕ) : ℝ := (89/1000)*log N

def infiniteHeight (N Q : ℕ) : ℝ := (496/1000)*log N-log Q

lemma infinite_actual_v {N : ℕ} (G : GRH) (hL : 4600 ≤ log N) :
    (738/1000:ℝ)/infiniteZ N ≤ vacant (r (infiniteZ N)) ∅ := by
  apply actual_v_lower G
  unfold infiniteZ
  linarith

lemma infinite_actual_card (N : ℕ) :
    (Fintype.card (I (infiniteZ N)):ℝ) ≤ exp ((89/1000:ℝ)*log N) :=
  actual_card_bound _

lemma infinite_actual_cap {N : ℕ} (G : GRH) (hL : 4600 ≤ log N) :
    (3/2:ℝ)*log N/vacant (r (infiniteZ N)) ∅ ≤ (log N)^2 := by
  have hv := infinite_actual_v G hL
  have hL0 : 0 < log N := by linarith
  have hz : 0 < infiniteZ N := by unfold infiniteZ; positivity
  have hv0 : 0 < vacant (r (infiniteZ N)) ∅ := vacant_pos _ (r_pos _) _
  have hh := div_le_div_of_nonneg_left (show 0 ≤ (3/2:ℝ)*log N by positivity)
    (div_pos (by norm_num) hz) hv
  calc
    _ ≤ (3/2:ℝ)*log N/((738/1000:ℝ)/infiniteZ N) := hh
    _ = (3/2:ℝ)*(89/1000)/(738/1000)*(log N)^2 := by
      unfold infiniteZ
      field_simp
    _ ≤ (log N)^2 := by nlinarith [sq_nonneg (log N)]

/-- Direct actual primitive reading at every required tabulated height,
uniformly for no mark, a single mark, and the two-mark products. -/
theorem infinite_actual_price (G : GRH) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hL : 4600 ≤ log N) (hX : 0 ≤ infiniteHeight N Q)
    (hQnum : Q.primeFactors.card ≤ 2)
    (hbig : ∀ p ∈ Q.primeFactors, infiniteZ N < log p) (hcN : N.Coprime Q)
    (symbol sign : Bool) (i : ℕ) (hi : start sign ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ infiniteHeight N Q/((10051/10000:ℝ)*infiniteZ N)) :
    signValue sign * centered (r (infiniteZ N)) (actual N (infiniteZ N) Q)
      (observable (r (infiniteZ N)) (infiniteC (r (infiniteZ N)) symbol (log N)) ∅ (fun _ => 1)) ≤
      (1003/1000:ℝ)*((points sign i:ℝ)/1000000000) := by
  let Z := infiniteZ N
  let v := vacant (r Z) ∅
  let x := infiniteHeight N Q
  let B := (10051/10000:ℝ)*Z*v
  let C := infiniteC (r Z) symbol (log N)
  have hZ : 200 ≤ Z := by unfold Z infiniteZ; linarith
  have hv : 0 < v := vacant_pos _ (r_pos _) _
  have hB : 0 < B := by
    unfold B
    exact mul_pos (mul_pos (by norm_num) (by linarith)) hv
  have hv' : (738/1000:ℝ)/((89/1000)*log N) ≤ v := infinite_actual_v G hL
  have hcard := infinite_actual_card N
  have hsym := infinite_symbol_bounds (r Z) (r_pos Z) symbol (log N) v hL hv hv' le_rfl hcard
  have hsource : ∀ x, 0 ≤ x → ∀ sign : Bool,
      InfiniteSupport (r Z) (log N) (184/10) ((log N)^2) x 1 (signValue sign) C
        (prefixAmplitude (headPrimes Z) []) ((13/1000:ℝ)*exp (-x)) := by
    intro x hx sign
    apply infinite_source _ (r_pos Z) _ _ _ _ _ hL hx _ (headPrimes_card (by linarith))
      ((headPrimes_cost (by linarith)).trans (by norm_num)) (by linarith) hsym.1
    cases sign <;> norm_num [signValue]
  have hcap : ∀ x a, (∀ p, a p ≤ 1) →
      InfiniteSupport (r Z) (log N) (184/10) ((log N)^2) x 1 (-1) C a (1002/1000) :=
    fun x a ha => infinite_negative_cap _ (r_pos Z) symbol (log N) v (184/10) x 1 hL hv hv' le_rfl hcard a ha
  have hs' : SpectralChen.Resolvent.x i ≤ physicalScale (r Z) (935/4096) B (tailPrimes Z) x := by
    unfold physicalScale B
    rw [tailPrimes_dimension (by linarith)]
    have hz : 0 < Z := by linarith
    change SpectralChen.Resolvent.x i ≤ x*v/((10051/10000:ℝ)*Z*v)
    rw [show x*v/((10051/10000:ℝ)*Z*v) = x/((10051/10000:ℝ)*Z) by field_simp [hv.ne',hz.ne']]
    exact hs
  have hp := infinite_grid_support (r Z) (actual_r_ge_one Z) (log N) (184/10) ((log N)^2)
    (935/4096) B hB (by norm_num) (tailPrimes_Bkey G hZ) C
    (headPrimes Z) hsource hcap (tailPrimes Z) (tailPrimes_nodup Z)
    (fun p hp hm => (disjoint_left.mp (head_tail_disjoint Z) hm (List.mem_toFinset.mpr hp)))
    (tailPrimes_clock G hZ) (tailPrimes_debit Z) x hX sign i hi hi' hs'
  rw [tailPrimes_amplitude] at hp
  have hf := actual_infinite_box G hN hQ hL (Z := Z) (k := 184/10) (v := v)
    (by unfold Z infiniteZ; linarith) (by linarith) hX hQnum hbig hcN hv le_rfl (infinite_actual_cap G hL)
  exact hp _ hf ∅ (fun _ => 1) (fun p => ⟨zero_le_one,le_rfl⟩)

lemma infinite_virtual_loss (G : GRH) {N : ℕ} (hL : 4600 ≤ log N) :
    eh ((log N)^2)*((3/2)*log N)/(vacant (r (infiniteZ N)) ∅) ≤ 1/1000000000000 := by
  have hv := infinite_actual_v G hL
  have hv0 : 0 < vacant (r (infiniteZ N)) ∅ := vacant_pos _ (r_pos _) _
  have hL0 : 0 < log N := by linarith
  have hcap := infinite_actual_cap G hL
  have h := mul_le_mul_of_nonneg_left hcap (show 0 ≤ eh ((log N)^2) by unfold eh; positivity)
  rw [←mul_div_assoc] at h
  apply h.trans
  unfold eh
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4600) hL 6
  rw [show 1/(576*((log N)^2)^4)*(log N)^2 = 1/(576*(log N)^6) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem infinite_F_reading (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 4600 ≤ log N) (hX : 0 ≤ infiniteHeight N Q)
    (hQnum : Q.primeFactors.card ≤ 2)
    (hbig : ∀ p ∈ Q.primeFactors, infiniteZ N < log p) (hcN : N.Coprime Q)
    (i : ℕ) (hi : start true ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ infiniteHeight N Q/((10051/10000:ℝ)*infiniteZ N)) :
    1-1/1000000000000-(1003/1000:ℝ)*((points true i:ℝ)/1000000000) ≤
      (Q.totient:ℝ)*starProgression N (infiniteZ N) Q (fun t => lowF ((log N)^2*K (N-t) (infiniteZ N))) /
      (((N:ℝ)/6)*activeSurvival N (infiniteZ N)) := by
  have hv := infinite_actual_v G hL
  have hv0 := vacant_pos (r (infiniteZ N)) (r_pos (infiniteZ N)) ∅
  have hcard := infinite_actual_card N
  have hsym := infinite_symbol_bounds (r (infiniteZ N)) (r_pos _) false (log N) _ hL hv0 hv le_rfl hcard
  obtain ⟨hh,_,_,_,_,htrace⟩ := infinite_scale_constants hL hv0 hv
  have htr : 1-1/1000000000000 ≤ analyticC (r (infiniteZ N)) (analyticSymbol false ((log N)^2)) ∅ := by
    exact (by linarith : 1-1/1000000000000 ≤ 1-1/(15*((log N)^2)^3*vacant (r (infiniteZ N)) ∅)).trans hsym.2.2.1
  apply F_reading N (infiniteZ N) Q hN hNpos hh htr
  simpa [signValue,infiniteC] using infinite_actual_price G hNpos hQ hL hX hQnum hbig hcN false true i hi hi' hs

theorem infinite_V_reading (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 4600 ≤ log N) (hX : 0 ≤ infiniteHeight N Q)
    (hQnum : Q.primeFactors.card ≤ 2)
    (hbig : ∀ p ∈ Q.primeFactors, infiniteZ N < log p) (hcN : N.Coprime Q)
    (i : ℕ) (hi : start false ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ infiniteHeight N Q/((10051/10000:ℝ)*infiniteZ N)) :
    (Q.totient:ℝ)*starProgression N (infiniteZ N) Q (fun t => lowV ((log N)^2*K (N-t) (infiniteZ N))) /
      (((N:ℝ)/6)*activeSurvival N (infiniteZ N)) ≤
      1+(1003/1000:ℝ)*((points false i:ℝ)/1000000000)+1/1000000000000 := by
  have hv := infinite_actual_v G hL
  have hv0 := vacant_pos (r (infiniteZ N)) (r_pos (infiniteZ N)) ∅
  have hcard := infinite_actual_card N
  have hsym := infinite_symbol_bounds (r (infiniteZ N)) (r_pos _) true (log N) _ hL hv0 hv le_rfl hcard
  obtain ⟨hh,_,_,_,_,htrace⟩ := infinite_scale_constants hL hv0 hv
  have h := V_reading N Q (infiniteZ N) hN hNpos hQ hh hsym.2.2.2
    (by simpa [signValue,infiniteC] using infinite_actual_price G hNpos hQ hL hX hQnum hbig hcN true false i hi hi' hs)
  linarith only [h,infinite_virtual_loss G hL]

end
end Second.Flow
