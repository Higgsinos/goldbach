import Second.Early.MicroCell
import Second.Early.FortyBook
import Second.Early.Reciprocal

/-! The sixty-fourth clock pays the actual ordinary marks on the fine
reciprocal bins, and uses the spectral tail beyond the final fine bin. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow SpectralChen.Lanes
open SignedReflection.Targets
open scoped Classical

set_option maxRecDepth 32768

theorem micro_mark_prime {q z : ℕ} (hq : q.Prime) (hz : 40 ≤ z) (h : (z:ℝ)/16 < log q) :
    13 ≤ q := by
  have hqpos : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hz' : (40:ℝ)/16 ≤ (z:ℝ)/16 := by
    have hz'' : (40:ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hl := SpectralChen.Resolvent.Finite.log_bound (x:=11) (a:=40) (b:=16) (by decide) (by decide) (by decide +kernel)
  have hl' : log (11:ℝ) ≤ (40:ℝ)/16 := by norm_num at hl ⊢; exact hl
  have hq' : (11:ℝ) < q := (log_lt_log_iff (by norm_num : (0:ℝ)<11) hqpos).mp (hl'.trans_lt (hz'.trans_lt h))
  have hq'' : 11 < q := by exact_mod_cast hq'
  by_contra! h'
  have he : q=12 := by omega
  subst q
  norm_num at hq

theorem micro_ordinary_point (G : GRH) {N q : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    (hq : q ∈ activeBand N (actualCell03 N g row hg hr hN hl hu).Z (actualCell03 N g row hg hr hN hl hu).Y) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H true
    let ts := ticks03.take g.count
    let k := row.lo*2/25
    let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
    let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
    c.starNormProgression c.VV q ≤ (1+eps)*W (shift 64 q)/((q:ℝ)-1) := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let cfg := config03Literal g.H true
  let ts := ticks03.take g.count
  let k := row.lo*2/25
  let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  obtain ⟨ha,hY⟩ := mem_filter.mp hq
  obtain ⟨_,hpr,hNq,hZ⟩ := mem_filter.mp ha
  have hqpos : (0:ℝ) < q := by exact_mod_cast hpr.pos
  have hj : shift 64 q ≤ 4*row.Y := by
    apply (shift_le (by decide) hpr.pos).mpr
    apply (log_le_iff_le_exp hqpos).mp
    change log q ≤ (row.Y:ℝ)/16 at hY
    push_cast
    linarith
  have hj' := hj.trans (geometry03 hg hr).2.2.2.2.2.2.2.2.1
  have hclock : log (q^1:ℕ)+((k-shift 64 q:ℕ):ℝ)/64 ≤ log N/2 := by
    have h := shift_time (by decide : 0 < 64) q
    have hh : (k:ℝ)/64 ≤ log N/2 := by
      have h' : ((row.lo*2/25:ℕ):ℝ) ≤ ((row.lo:ℝ)*2)/25 := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (m:=row.lo*2) (n:=25) (α:=ℝ))
      change ((row.lo*2/25:ℕ):ℝ)/64 ≤ log N/2
      linarith
    rw [pow_one,Nat.cast_sub hj']
    linarith
  have hlarge := micro_mark_prime hpr (geometry03 hg hr).2.2.2.2.2.2.2.2.2.1 hZ
  have hU := micro_mark_cell_upper G (q:=q) (a:=1) hg hr hN he hl hu hpr (by decide) hlarge hNq hZ hcheck
    (Nat.sub_le _ _) hclock
  rw [pow_one,Nat.totient_prime hpr,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hU
  have hW := packedMajor_one (cfg.packedProfile ts).2 (cfg.H+1) k (shift 64 q)
  have hE : 0 ≤ eps := by
    unfold eps eh
    have hv := vacant03 ((geometry03 hg hr).2.2.2.2.2.2.2.2.2.2)
    have hv' : (0:ℝ) < vacant (r c.Z) ∅ := by change (0:ℝ) < vacant (r ((row.Z:ℝ)/16)) ∅; linarith
    positivity
  have hEq := packedMajor_eq_price cfg ts k (shift 64 q)
  have hU' : c.starNormProgression c.VV q ≤ (W (shift 64 q)+eps)/((q:ℝ)-1) := by
    rw [show W (shift 64 q)=1+priceAt cfg ts false (k-shift 64 q) from hEq]
    exact hU
  have hmul := mul_nonneg hE (sub_nonneg.mpr hW)
  have hq' : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
  exact hU'.trans (div_le_div_of_nonneg_right (by nlinarith only [hmul]) (by linarith))

/-- Transport a finite set of true primes to its exact logarithmic bins. -/
theorem core03_weighted (s : Finset ℕ) {i j : ℕ} (hi : 160 ≤ i) (hj : j ≤ 832)
    (hs : ∀ p ∈ s,p.Prime ∧ shift 64 p ∈ Ioc i j)
    (W : ℕ → ℝ) (hW : ∀ l,0 ≤ W l)
    (hc : ∀ l ∈ Ioc i j,checkCore03 l=true) :
    (∑ p ∈ s,W (shift 64 p)/((p:ℝ)-1)) ≤ ∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l := by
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
  have hsum := (actual_core03 hlo hhi (hc l hl) f hf).1
  change (∑ p ∈ f,W (shift 64 p)/((p:ℝ)-1)) ≤ ((bins03[l]?.getD (0,0)).1:ℝ)/S*W l
  have he : (∑ p ∈ f,W (shift 64 p)/((p:ℝ)-1)) = (∑ p ∈ f,1/((p:ℝ)-1))*W l := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [(hf p hp).2]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hsum (hW l)

/-- All ordinary marks occupy either a fine reciprocal bin or the
subsequent finite spectral interval. -/
theorem weighted_ordinary03 (G : GRH) (s : Finset ℕ) {i j : ℕ}
    (hi : 160 ≤ i) (hi' : i ≤ 832) (hij : i ≤ j)
    (hs : ∀ p ∈ s,p.Prime ∧ shift 64 p ∈ Ioc i j)
    (W : ℕ → ℝ) (hW : ∀ l,0 ≤ W l) (hm : Monotone W)
    (hc : ∀ l ∈ Ioc i (min j 832),checkCore03 l=true)
    (ht : ∀ l ∈ Ioc 832 j,checkTail03 l=true) :
    (∑ p ∈ s,W (shift 64 p)/((p:ℝ)-1)) ≤
      (∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l)+
        (if 832<j then ((2*err03 j:ℕ):ℝ)/S*W j else 0) := by
  by_cases h : j ≤ 832
  · rw [ite_eq_right (by omega),add_zero]
    apply core03_weighted s hi h hs W hW
    simpa [min_eq_left h] using hc
  have h' : 832 < j := by omega
  let s₁ := s.filter (fun p => shift 64 p ≤ 832)
  let s₂ := s.filter (fun p => ¬ shift 64 p ≤ 832)
  have hs₁ : ∀ p ∈ s₁,p.Prime ∧ shift 64 p ∈ Ioc i 832 := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,mem_Ioc.mpr ⟨(mem_Ioc.mp (hs p hp).2).1,hh⟩⟩
  have hs₂ : ∀ p ∈ s₂,p.Prime ∧ exp (832/64) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/64) := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    obtain ⟨hpr,hi⟩ := hs p hp
    have ht₁ := shift_le (r:=832) (by decide : 0 < 64) hpr.pos (p:=p)
    have ht₂ := shift_le (r:=j) (by decide : 0 < 64) hpr.pos (p:=p)
    exact ⟨hpr,lt_of_not_ge (fun h => hh (ht₁.mpr (by simpa using h))),ht₂.mp (mem_Ioc.mp hi).2⟩
  have h₁ := core03_weighted s₁ hi le_rfl hs₁ W hW (by simpa [min_eq_right h'.le] using hc)
  have h₂ := actual_tail03 G h' s₂ hs₂ W hW hm ht
  rw [← sum_filter_add_sum_filter_not s (fun p => shift 64 p ≤ 832),ite_eq_left h']
  have hdisj : Disjoint (Ioc i 832) (Ioc 832 j) := by
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    have h₁' := (mem_Ioc.mp h₁).2
    have h₂' := (mem_Ioc.mp h₂).1
    omega
  have hUnion : Ioc i 832 ∪ Ioc 832 j = Ioc i j := by
    ext l
    simp only [mem_union,mem_Ioc]
    omega
  rw [← hUnion,sum_union hdisj]
  change (∑ p ∈ s₁,W (shift 64 p)/((p:ℝ)-1))+(∑ p ∈ s₂,W (shift 64 p)/((p:ℝ)-1)) ≤ _
  linarith only [h₁,h₂]

theorem actual_ordinary03_bound (G : GRH) {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : ((config03Literal g.H true).packedProfile (ticks03.take g.count)).1=true)
    (hc : ∀ l ∈ Ioc (4*row.Z) (min (4*row.Y) 832),checkCore03 l=true)
    (ht : ∀ l ∈ Ioc 832 (4*row.Y),checkTail03 l=true) :
    let c := actualCell03 N g row hg hr hN hl hu
    let cfg := config03Literal g.H true
    let ts := ticks03.take g.count
    let k := row.lo*2/25
    let i := 4*row.Z
    let j := 4*row.Y
    let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
    let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
    (∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ (1+eps)*(
      (∑ l ∈ Ioc i j,((bins03[l]?.getD (0,0)).1:ℝ)/S*W l)+
        (if 832<j then ((2*err03 j:ℕ):ℝ)/S*W j else 0)) := by
  dsimp only
  let c := actualCell03 N g row hg hr hN hl hu
  let cfg := config03Literal g.H true
  let ts := ticks03.take g.count
  let k := row.lo*2/25
  let i := 4*row.Z
  let j := 4*row.Y
  let W := packedMajor (cfg.packedProfile ts).2 (cfg.H+1) k
  let eps := eh 16384*((3/2)*log N)/(vacant (r c.Z) ∅)
  have hgeom := geometry03 hg hr
  obtain ⟨_,_,_,_,hZY,_,_,hk,_,hZlo,hZhi⟩ := hgeom
  have hf := PackedGrid.fit_of_ok (packedReplay_final_ok cfg 0 ts cfg.packedInitial hcheck)
  have hm : Monotone W := packedMajor_mono hf (Nat.lt_succ_of_le hk)
  have hw : ∀ l,0 ≤ W l := fun l => zero_le_one.trans (packedMajor_one (cfg.packedProfile ts).2 (cfg.H+1) k l)
  have hpr (p : ℕ) (hp : p ∈ activeBand N c.Z c.Y) : p.Prime ∧ shift 64 p ∈ Ioc i j := by
    obtain ⟨ha,hY⟩ := mem_filter.mp hp
    obtain ⟨_,hpr,_,hZ⟩ := mem_filter.mp ha
    have hpos : (0:ℝ)<p := by exact_mod_cast hpr.pos
    refine ⟨hpr,mem_Ioc.mpr ⟨?_,?_⟩⟩
    · rw [←not_le,shift_le (by decide) hpr.pos]
      apply not_le.mpr
      apply (lt_log_iff_exp_lt hpos).mp
      change (row.Z:ℝ)/16 < log p at hZ
      unfold i
      push_cast
      linarith
    · apply (shift_le (by decide) hpr.pos).mpr
      apply (log_le_iff_le_exp hpos).mp
      change log p ≤ (row.Y:ℝ)/16 at hY
      unfold j
      push_cast
      linarith
  have hsum := weighted_ordinary03 G (activeBand N c.Z c.Y) (by unfold i; omega) (by unfold i; omega)
    (by unfold i j; omega) hpr W hw hm hc ht
  have heps : 0 ≤ eps := by
    have hv := vacant03 hZhi
    have hv' : (0:ℝ) < vacant (r c.Z) ∅ := by change (0:ℝ) < vacant (r ((row.Z:ℝ)/16)) ∅; linarith
    unfold eps eh
    positivity
  have hpoints := sum_le_sum (s:=activeBand N c.Z c.Y) (fun q hq => micro_ordinary_point G hg hr hN he hl hu hcheck hq)
  change (∑ q ∈ activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤
    ∑ q ∈ activeBand N c.Z c.Y,(1+eps)*W (shift 64 q)/((q:ℝ)-1) at hpoints
  simp_rw [mul_div_assoc,←mul_sum] at hpoints
  exact hpoints.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
end Second.Early
