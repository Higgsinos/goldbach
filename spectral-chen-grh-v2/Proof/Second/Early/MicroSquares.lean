import Second.Early.MicroBook

/-! The actual prime-square column may use either its primitive clock
price or its residue-class mass bound. The minimum is taken separately
at each true prime. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open SignedReflection.Targets
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def squareOffer03 (W : ℕ→ℝ) (U : ℝ) (k j : ℕ) : ℝ :=
  if 2*j ≤ k then min U (W (2*j)) else U

theorem squareOffer03_nonneg {W : ℕ→ℝ} {U : ℝ} (hU : 0 ≤ U) (hW : ∀ l,0 ≤ W l) (k j : ℕ) :
    0 ≤ squareOffer03 W U k j := by
  unfold squareOffer03
  split
  · exact le_min hU (hW _)
  · exact hU

theorem micro_cell_square_point (G : GRH) {N q : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    (hq : q ∈ activePrimes N (actualCell03 N g row hg hr hN hl hu).Z)
    (hU : (log N/4)/(vacant (r (actualCell03 N g row hg hr hN hl hu).Z) ∅) ≤ U) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H true
    let ts := ticks03.take g.count
    let k := row.lo*2/25
    let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
    let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
    c.starNormProgression c.VV (q^2) ≤
      (1+eps)*squareOffer03 W U k (shift 64 q)/((q:ℝ)*((q:ℝ)-1))+2*(log N/4)/c.Bstar := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let cfg := config03Literal g.H true
  let ts := ticks03.take g.count
  let k := row.lo*2/25
  let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  let den := (q:ℝ)*((q:ℝ)-1)
  let endCost := 2*(log N/4)/c.Bstar
  obtain ⟨_,hpr,hNq,hZ⟩ := mem_filter.mp hq
  have hZlo := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.1
  have hZhi := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.2
  have hZ' : log 3 ≤ c.Z := by
    change log 3 ≤ (row.Z:ℝ)/16
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have hh : (40:ℝ) ≤ row.Z := by exact_mod_cast hZlo
    linarith
  have hV : (0:ℝ) < vacant (r c.Z) ∅ := (by norm_num : (0:ℝ)<0.16).trans_le (vacant03 hZhi)
  have hU' : 0 ≤ U := (by positivity : 0 ≤ (log N/4)/(vacant (r c.Z) ∅)).trans hU
  have heps : 0 ≤ eps := by unfold eps eh; positivity
  have hden : 0 < den := by
    have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
    unfold den
    positivity
  have hEnd : 0 ≤ endCost := by unfold endCost; positivity [c.positiveNorm]
  have hd := c.square_star_cap he hN hZ' hpr hZ rfl
  have hcap : c.starNormProgression c.VV (q^2) ≤ (1+eps)*U/den+endCost := by
    have hh := mul_nonneg heps hU'
    refine hd.trans (add_le_add ?_ (le_refl endCost))
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [hU,hh]) hden.le
  by_cases h : 2*shift 64 q ≤ k
  · have hclock : log (q^2:ℕ)+((k-2*shift 64 q:ℕ):ℝ)/64 ≤ log N/2 := by
      have h' := shift_time (by decide : 0 < 64) q
      have hh : (k:ℝ)/64 ≤ log N/2 := by
        have h'' : ((row.lo*2/25:ℕ):ℝ) ≤ (row.lo:ℝ)*2/25 := by
          simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (m:=row.lo*2) (n:=25) (α:=ℝ))
        change ((row.lo*2/25:ℕ):ℝ)/64 ≤ log N/2
        linarith
      rw [Nat.cast_pow,log_pow,Nat.cast_sub h]
      push_cast
      linarith
    have hlarge := micro_mark_prime hpr hZlo hZ
    have hs := micro_mark_cell_upper G (q:=q) (a:=2) hg hr hN he hl hu hpr (by decide) hlarge hNq hZ hcheck
      (Nat.sub_le _ _) hclock
    have hφ : (q^2).totient=q*(q-1) := by rw [Nat.totient_prime_pow hpr (by decide)]; simp
    rw [hφ,Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hs
    have hW := packedMajor_one (cfg.packedProfile ts).2 (cfg.H+1) k (2*shift 64 q)
    have hEq := packedMajor_eq_price cfg ts k (2*shift 64 q)
    have hn : c.starNormProgression c.VV (q^2) ≤ (W (2*shift 64 q)+eps)/den := by
      rw [show W (2*shift 64 q)=1+priceAt cfg ts false (k-2*shift 64 q) from hEq]
      exact hs
    have hmul := mul_nonneg heps (sub_nonneg.mpr hW)
    have hprim : c.starNormProgression c.VV (q^2) ≤ (1+eps)*W (2*shift 64 q)/den+endCost := by
      exact (hn.trans (div_le_div_of_nonneg_right (by nlinarith only [hmul]) hden.le)).trans (le_add_of_nonneg_right hEnd)
    rw [squareOffer03,ite_eq_left h]
    rcases le_total U (W (2*shift 64 q)) with hh|hh
    · rw [min_eq_left hh]; exact hcap
    · rw [min_eq_right hh]; exact hprim
  · rw [squareOffer03,ite_eq_right h]
    exact hcap

theorem core03_weighted_square (s : Finset ℕ) {i j : ℕ} (hi : 160 ≤ i) (hj : j ≤ 832)
    (hs : ∀ p ∈ s,p.Prime ∧ shift 64 p ∈ Ioc i j)
    (W : ℕ → ℝ) (hW : ∀ l,0 ≤ W l)
    (hc : ∀ l ∈ Ioc i j,checkCore03 l=true) :
    (∑ p ∈ s,W (shift 64 p)/((p:ℝ)*((p:ℝ)-1))) ≤ ∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).2:ℝ)/S*W l := by
  rw [← sum_fiberwise_of_maps_to (fun p hp => (hs p hp).2)]
  apply sum_le_sum
  intro l hl
  have hlo : 161 ≤ l := by have h := (mem_Ioc.mp hl).1; omega
  have hhi := (mem_Ioc.mp hl).2.trans hj
  let f := s.filter (fun p => shift 64 p=l)
  have hf : ∀ p ∈ f,p.Prime ∧ shift 64 p=l := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,he⟩
  have hsum := (actual_core03 hlo hhi (hc l hl) f hf).2
  change (∑ p ∈ f,W (shift 64 p)/((p:ℝ)*((p:ℝ)-1))) ≤ ((bins03[l]?.getD (0,0)).2:ℝ)/S*W l
  have he : (∑ p ∈ f,W (shift 64 p)/((p:ℝ)*((p:ℝ)-1))) = (∑ p ∈ f,1/((p:ℝ)*((p:ℝ)-1)))*W l := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [(hf p hp).2]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hsum (hW l)

end Second.Early
