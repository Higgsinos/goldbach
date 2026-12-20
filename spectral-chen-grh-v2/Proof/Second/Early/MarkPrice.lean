import Second.Early.PackedActual
import Second.Early.PrimePower
import Second.Early.Cell

/-! The scalar price attached to a genuine marked power at its
remaining primitive height. -/
noncomputable section
namespace Second.Early
open Second.Rows Second.Rows.ActualDensity Second.Flow
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical

theorem forty_star_mark_price (G : GRH) {N q a : ℕ} {Z : ℝ}
    (c : Config) (ts : List Tick) (hc : 0 < c.k) (hcenter : c.realCenter = -0.061)
    (hN : Even N) (hNpos : 16 ≤ (N:ℝ)) (hL : 42 ≤ log N) (hL' : log N ≤ 56)
    (hq : q.Prime) (ha : 1 ≤ a) (hqZ : Z < log q) (hqN : ¬q ∣ N) (hlarge : 59 ≤ q)
    (hz : Z ≤ log N/10) (hH : log N ≤ c.realH)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hV : vacant (r Z) ∅ ≤ activeSurvival N Z)
    (hcheck : (c.packedProfile ts).1=true)
    (hvalid : (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter
      10000000 (compactC (r Z) true) (fun _=>1) c.k)
    {i : ℕ} (hi : i ≤ c.H) (hheight : log (q^a:ℕ)+(i:ℝ)/c.k ≤ log N/2) :
    Second.Rows.starProgression N Z (q^a) (fun t => lowV (16384*K (N-t) Z))/normalizer N Z ≤ (1+priceAt c ts false i+eh 16384*((3/2)*log N)/(vacant (r Z) ∅))/(q^a).totient := by
  let Q := q^a
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨hQ,hbig,hcop,hcount⟩ := primePower_conditions hq ha hqZ hqN
  have hm := mark45_conditions hq ha hlarge
  have h1 : q^a ≠ 1 := by
    have hl := primePower_lower hq ha
    omega
  have hβ : (Q.totient:ℝ)/Q ≤ 1 := (div_le_one (by exact_mod_cast hQ)).mpr (by exact_mod_cast Nat.totient_le Q)
  have hbox := forty_box G hNpos hL hL' hQ hz (by linarith : log Q ≤ c.realH/2-(i:ℝ)/c.k) hheight
    (hv.trans hV) hβ hbig hcop hcount (Or.inr hm)
  have hc' : Feasible (r Z) c.realH (50/193) c.realCenter 10000000 ((i:ℝ)/c.k) 1 (actual N Z Q) := by
    simpa only [hcenter,ite_eq_right h1,eta] using hbox
  have hh := packed_V_price c ts hN hn hQ hc hv hcard hcheck hvalid hi hc'
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  change Second.Rows.starProgression N Z Q _/normalizer N Z ≤ _/(Q.totient:ℝ)
  apply (le_div_iff₀ hφ).mpr
  convert hh using 1 <;> unfold normalizer <;> ring

theorem forty_star_plain_price (G : GRH) {N : ℕ} {Z : ℝ}
    (c : Config) (ts : List Tick) (hc : 0 < c.k) (hcenter : c.realCenter=0.601)
    (hN : Even N) (hNpos : 16 ≤ (N:ℝ)) (hL : 42 ≤ log N) (hL' : log N ≤ 56)
    (hz : Z ≤ log N/10) (hH : log N ≤ c.realH)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hV : vacant (r Z) ∅ ≤ activeSurvival N Z)
    (hcheck : (c.packedProfile ts).1=true)
    (hvalid : (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter
      10000000 (compactC (r Z) false) (fun _=>1) c.k)
    {i : ℕ} (hi : i ≤ c.H) (hheight : (i:ℝ)/c.k ≤ log N/2) :
    1-(16/1000000000000:ℝ)-priceAt c ts true i ≤ Second.Rows.starProgression N Z 1 (fun t => lowF (16384*K (N-t) Z))/normalizer N Z := by
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hH' : log (1:ℝ) ≤ c.realH/2-(i:ℝ)/c.k := by rw [log_one]; linarith
  have hheight' : log (1:ℝ)+(i:ℝ)/c.k ≤ log N/2 := by simpa using hheight
  have hbox := forty_box G (Q:=1) hNpos hL hL' (by decide) hz (by simpa using hH')
    (by simpa using hheight') (hv.trans hV) (β:=1) (by norm_num) (by simp) (by simp) (by simp) (Or.inl rfl)
  have hc' : Feasible (r Z) c.realH (50/193) c.realCenter 10000000 ((i:ℝ)/c.k) 1 (actual N Z 1) := by
    simpa only [hcenter,ite_true,eta] using hbox
  have hh := packed_F_price c ts hN hn hc hv hcard hcheck hvalid hi hc'
  simpa [normalizer] using hh

end Second.Early


