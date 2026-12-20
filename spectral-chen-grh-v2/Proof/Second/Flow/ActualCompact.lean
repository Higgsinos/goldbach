import Second.Flow.ActualInterface
import Second.Rows.ActivationRead
import Second.Flow.PriceTable

namespace Second.Flow

open Finset Real
open Second.Rows
open Second.Rows.ActualDensity
open SignedReflection.Targets
open SpectralChen.Intervals.Rows.Quadratic (eta)
open scoped Classical
noncomputable section

lemma actual_compact_symbol (N : ℕ) (Z : ℝ) (hZ : Z ≤ log N/10) (hL : log N ≤ 4600)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (symbol : Bool) :
    (∀ R : Finset (I Z), |compactC (r Z) symbol R-1| ≤ 16/10000000) ∧
    (∀ R : Finset (I Z), |compactC (r Z) symbol R| ≤ 1000002/1000000) ∧
    (∀ (R : Finset (I Z)) (a : I Z → ℝ), InAmplitude (fun _ => 1) a → ∀ s,
      -(16/1000000000000:ℝ) ≤ observable (r Z) (compactC (r Z) symbol) R a s) ∧
    1-(16/1000000000000:ℝ) ≤ compactC (r Z) symbol ∅ ∧ compactC (r Z) symbol ∅ ≤ 1 :=
  compact_symbol_bounds _ (r_pos Z) symbol hv ((actual_card_bound Z).trans (exp_le_exp.mpr (by linarith)))

lemma actual_compact_price (G : GRH) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {Z H : ℝ} (hZ : Z ≤ log N/10) (hH : log N ≤ H) (hH' : H ≤ 4600)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p∈Q.primeFactors, Z < log p) (hcN : N.Coprime Q)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) {k i : ℕ} (hx : log Q+(i:ℝ)/k ≤ log N/2)
    (symbol sign : Bool) (P : AffineNat)
    (hvalid : AffineValid (r Z) H eta 0.601 10000000 (compactC (r Z) symbol) (fun _ => 1) k sign i P) :
    signValue sign*centered (r Z) (actual N Z Q)
      (observable (r Z) (compactC (r Z) symbol) ∅ (fun _ => 1)) ≤ P.eval 1 := by
  exact hvalid 1 zero_lt_one le_rfl _ (actual_compact_box G hN hQ hL hZ hH hx hQnum hbig hcN hv hH')
    ∅ (fun _ => 1) (fun p => ⟨zero_le_one,le_rfl⟩)

lemma compact_virtual_loss {N : ℕ} {Z : ℝ} (hL : log N ≤ 4600)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) :
    eh 16384*((3/2)*log N)/(vacant (r Z) ∅) ≤ 2/10000000000000 := by
  have hv0 : 0 < vacant (r Z) ∅ := (by norm_num : (0:ℝ) < 1/1000).trans_le hv
  apply (div_le_iff₀ hv0).mpr
  unfold eh
  linarith only [hL,hv]

theorem compact_F_reading (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {Z H : ℝ} (hZ : Z ≤ log N/10) (hH : log N ≤ H) (hH' : H ≤ 4600)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p∈Q.primeFactors, Z < log p) (hcN : N.Coprime Q)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) {k i : ℕ} (hx : log Q+(i:ℝ)/k ≤ log N/2)
    (P : AffineNat)
    (hvalid : AffineValid (r Z) H eta 0.601 10000000 (compactC (r Z) false) (fun _ => 1) k true i P) :
    1-16/1000000000000-P.eval 1 ≤ (Q.totient:ℝ)*starProgression N Z Q (fun t => lowF (16384*K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) := by
  have hsym := actual_compact_symbol N Z hZ (hH.trans hH') hv false
  have hp := actual_compact_price G hNpos hQ hL hZ hH hH' hQnum hbig hcN hv hx false true P hvalid
  exact F_reading _ _ _ hN hNpos (by norm_num) hsym.2.2.2.1 (by simpa [compactC,signValue] using hp)

theorem compact_V_reading (G : GRH) {N Q : ℕ} (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q)
    (hL : 42 ≤ log N) {Z H : ℝ} (hZ : Z ≤ log N/10) (hH : log N ≤ H) (hH' : H ≤ 4600)
    (hQnum : Q.primeFactors.card ≤ 2) (hbig : ∀ p∈Q.primeFactors, Z < log p) (hcN : N.Coprime Q)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) {k i : ℕ} (hx : log Q+(i:ℝ)/k ≤ log N/2)
    (P : AffineNat)
    (hvalid : AffineValid (r Z) H eta 0.601 10000000 (compactC (r Z) true) (fun _ => 1) k false i P) :
    (Q.totient:ℝ)*starProgression N Z Q (fun t => lowV (16384*K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) ≤ 1+P.eval 1+2/10000000000000 := by
  have hsym := actual_compact_symbol N Z hZ (hH.trans hH') hv true
  have hp := actual_compact_price G hNpos hQ hL hZ hH hH' hQnum hbig hcN hv hx true false P hvalid
  have h := V_reading N Q Z hN hNpos hQ (by norm_num : (64:ℝ) ≤ 16384) hsym.2.2.2.2
    (by simpa [compactC,signValue] using hp)
  linarith only [h,compact_virtual_loss (hH.trans hH') hv]

lemma actual_compact_vlower (G : GRH) {Z : ℝ} (hZ : Z ≤ 460) :
    (1/1000:ℝ) ≤ vacant (r Z) ∅ := by
  by_cases hz : 15 ≤ Z
  · exact (by
      rw [le_div_iff₀ (by linarith : 0 < Z)]
      linarith : (1/1000:ℝ) ≤ (738/1000:ℝ)/Z).trans (actual_v_lower G hz)
  · rw [actual_vacant_eq_W]
    have h := SignedReflection.Reciprocal.Product.lower G (v:=15) (by norm_num)
      (lowPrimes Z) (fun p hp => by
        obtain ⟨hpr,hp3,hpZ⟩ := lowPrime_spec hp
        exact ⟨hpr,hp3,(log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp (hpZ.trans (le_of_not_ge hz))⟩)
    linarith

end
end Second.Flow