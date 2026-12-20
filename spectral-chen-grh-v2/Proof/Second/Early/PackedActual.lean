import Second.Early.PackedSource
import Second.Early.PackedEnvelope
import Second.Early.ActualPrice

/-! Complete actual low-prime activation from the certified packed replay,
followed by the F and V scalar readings. -/
noncomputable section
namespace Second.Early
open Second.Flow Second.Rows.ActualDensity
open SpectralChen.Lanes
open Finset Real
open scoped Classical

theorem packedReplay_final_ok (c : Config) (n : ℕ) (ts : List Tick) (g : PackedGrid)
    (h : (c.packedReplay n ts g).1=true) :
    (c.packedReplay n ts g).2.ok (c.H+1)=true := by
  induction ts generalizing n g with
  | nil => exact h
  | cons t ts ih =>
    simp only [Config.packedReplay,Bool.and_eq_true] at h ⊢
    exact ih _ _ h.2

theorem packed_actual_valid (c : Config) (Z : ℝ) (symbol : Bool) (hc : c.geometryOK)
    (hf : ∀ i ≤ c.H,lane c.fast i ≤ E) (hfast : c.fastValid)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅) (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (ts : List Tick) (hP : ∀ t ∈ ts,t.prime ∈ lowPrimes Z) (hn : (ts.map Tick.prime).Nodup)
    (hall : ∀ p ∈ lowPrimes Z,p ∈ ts.map Tick.prime)
    (hcheck : TickListOK c 0 1 ts) (hgates : ∀ t ∈ ts,t.gate ≤ 1000000)
    (hpacked : (c.packedProfile ts).1=true) :
    (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter 10000000
      (compactC (r Z) symbol) (fun _ => 1) c.k := by
  let s := liftTicks ts hP
  have hs : s.map Prod.snd=ts := liftTicks_second ts hP
  have hval : (s.map Prod.fst).map Subtype.val=ts.map Tick.prime := liftTicks_val ts hP
  have hn' : (s.map Prod.fst).Nodup := List.Nodup.of_map Subtype.val (hval.symm ▸ hn)
  have hvals : ∀ a ∈ s,a.1.val=a.2.prime := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    rfl
  have hok := schedule_of_ticks c hc.2.1 (∅ : Finset (I Z)) s hn'
    (fun p hp => notMem_empty _) hvals (by simpa [s,hs,modeList] using hcheck)
  have hfull : endSet ∅ s=univ := by
    ext p
    rw [endSet_mem]
    simp only [notMem_empty,false_or,mem_univ,iff_true]
    have hp : p.val ∈ (s.map Prod.fst).map Subtype.val := by
      rw [hval]
      exact hall p.val p.property
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
    exact (Subtype.ext he : q=p) ▸ hq
  have hh := packed_profile_valid c hc hf hfast (r Z) (r_pos Z) symbol hv hcard s hok
    (by rw [hs]; exact hgates) hfull (by rw [hs]; exact hpacked)
  rw [hs] at hh
  exact hh

def priceAt (c : Config) (ts : List Tick) (reverse : Bool) (i : ℕ) : ℝ :=
  (lane ((c.packedProfile ts).2.envelope (c.H+1) reverse) i:ℝ)/priceScale

theorem packed_F_price {N Q : ℕ} {Z : ℝ} (c : Config) (ts : List Tick)
    (hN : Even N) (hNpos : 0 < N) (hc : 0 < c.k)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅)
    (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hpacked : (c.packedProfile ts).1=true)
    (hvalid : (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter
      10000000 (compactC (r Z) false) (fun _=>1) c.k)
    {i : ℕ} (hi : i ≤ c.H) (hbox : Feasible (r Z) c.realH (50/193) c.realCenter
      10000000 ((i:ℝ)/c.k) 1 (actual N Z Q)) :
    1-(16/1000000000000:ℝ)-priceAt c ts true i ≤ (Q.totient:ℝ)*Second.Rows.starProgression N Z Q
        (fun t => Second.Rows.lowF (16384*Second.Rows.K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) := by
  have hfit := PackedGrid.fit_of_ok (packedReplay_final_ok c 0 ts c.packedInitial hpacked)
  have hsup := PackedGrid.envelope_support (c.packedProfile ts).2 hfit hc
    (by norm_num : (0:ℝ) ≤ 50/193) hvalid true (by omega : i < c.H+1) (by norm_num : (0:ℝ) < 1) le_rfl
  have hp := hsup (actual N Z Q) hbox ∅ (fun _ => 1) (fun p => ⟨by norm_num,le_rfl⟩)
  have ht := (compact_symbol_bounds (r Z) (r_pos Z) false hv hcard).2.2.2.1
  apply F_reading N Z Q hN hNpos (h:=16384) (by norm_num) ht
  simpa [signValue,priceAt,compactC] using hp

theorem packed_V_price {N Q : ℕ} {Z : ℝ} (c : Config) (ts : List Tick)
    (hN : Even N) (hNpos : 0 < N) (hQ : 0 < Q) (hc : 0 < c.k)
    (hv : (1/1000:ℝ) ≤ vacant (r Z) ∅)
    (hcard : (Fintype.card (I Z):ℝ) ≤ exp 460)
    (hpacked : (c.packedProfile ts).1=true)
    (hvalid : (c.packedProfile ts).2.Valid (c.H+1) (r Z) c.realH (50/193) c.realCenter
      10000000 (compactC (r Z) true) (fun _=>1) c.k)
    {i : ℕ} (hi : i ≤ c.H) (hbox : Feasible (r Z) c.realH (50/193) c.realCenter
      10000000 ((i:ℝ)/c.k) 1 (actual N Z Q)) :
    (Q.totient:ℝ)*Second.Rows.starProgression N Z Q
        (fun t => Second.Rows.lowV (16384*Second.Rows.K (N-t) Z))/
        (((N:ℝ)/6)*activeSurvival N Z) ≤ 1+priceAt c ts false i+Second.Rows.eh 16384*((3/2)*log N)/(vacant (r Z) ∅) := by
  have hfit := PackedGrid.fit_of_ok (packedReplay_final_ok c 0 ts c.packedInitial hpacked)
  have hsup := PackedGrid.envelope_support (c.packedProfile ts).2 hfit hc
    (by norm_num : (0:ℝ) ≤ 50/193) hvalid false (by omega : i < c.H+1) (by norm_num : (0:ℝ) < 1) le_rfl
  have hp := hsup (actual N Z Q) hbox ∅ (fun _=>1) (fun p => ⟨by norm_num,le_rfl⟩)
  have ht := (compact_symbol_bounds (r Z) (r_pos Z) true hv hcard).2.2.2.2
  apply V_reading N Q Z hN hNpos hQ (h:=16384) (by norm_num) ht
  simpa [signValue,priceAt,compactC] using hp

end Second.Early


