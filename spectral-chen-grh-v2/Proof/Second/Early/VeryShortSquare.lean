import Second.Early.VeryShortPrices
import Second.Rows.OddSquareTail

/-! Each square uses its own admissible primitive height and the exact
residue cap. The terminal price is taken over actual large primes. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem prime_above02 {q : ℕ} (hq : q.Prime) (hZ : Z02<log q) : 11 ≤ q := by
  have hqpos : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hh := (lt_log_iff_exp_lt hqpos).mp hZ
  rw [show exp Z02=7 by unfold Z02; rw [exp_log (by norm_num : (0:ℝ)<7)]] at hh
  have h : 7<q := by exact_mod_cast hh
  by_contra! h'
  interval_cases q <;> norm_num at hq

theorem square02_mass_real {N q : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hu : log N<((row.left+1:ℕ):ℝ)/16) (hq : q.Prime) (hZ : Z02<log q) :
    let c := actualCell02 N row hr hN hu
    c.starNormProgression c.VV (q^2) ≤ ((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1))+2*(log N/4)/c.Bstar := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  have hZ' : log 3 ≤ c.Z := log_le_log (by norm_num) (by norm_num)
  have hd := c.square_star_cap he hN hZ' hq hZ rfl
  have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  change c.starNormProgression c.VV (q^2) ≤ (log N/4)/(vacant (r Z02) ∅*((q:ℝ)*((q:ℝ)-1)))+2*(log N/4)/c.Bstar at hd
  refine hd.trans (add_le_add ?_ le_rfl)
  rw [vacant02]
  have hL : log N/4 ≤ ((row.left+1:ℕ):ℝ)/64 := by linarith
  refine (div_le_div_of_nonneg_right hL (by positivity : 0 ≤ (5/16:ℝ)*((q:ℝ)*((q:ℝ)-1)))).trans_eq ?_
  field_simp [show (q:ℝ)-1≠0 by linarith,show (q:ℝ)≠0 by linarith]
  <;>ring

theorem square02_fee_real {q : ℕ} (row : Row02) (hq : q.Prime) :
    ((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1)) ≤ (squareMassFee02 row q:ℝ)/scale02 := by
  have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hd : 0<20*q*(q-1) := by positivity [hq.pos,Nat.sub_pos_of_lt hq.one_lt]
  have h := ceilNat_le_real (scale02*(row.left+1)) _ hd
  unfold squareMassFee02
  apply (le_div_iff₀ (by norm_num [scale02])).mpr
  push_cast [Nat.cast_sub hq.one_lt.le] at h ⊢
  convert h using 1 <;> field_simp <;> ring

theorem square02_point (G : GRH) {N q l : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16)
    (hq : q∈activePrimes N Z02) (htable : (q,l)∈primes02) :
    let c := actualCell02 N row hr hN hu
    c.starNormProgression c.VV (q^2) ≤ (1+eh 16384*((3/2)*log N)/(vacant (r Z02) ∅))*(squareFee02 row q l:ℝ)/scale02+2*(log N/4)/c.Bstar := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  let eps := eh 16384*((3/2)*log N)/(vacant (r Z02) ∅)
  let endpoint := 2*(log N/4)/c.Bstar
  obtain ⟨_,hpr,hNq,hZ⟩ := mem_filter.mp hq
  have hqpos : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
  have hE : 0 ≤ eps := by unfold eps eh; rw [vacant02]; positivity
  have hEnd : 0 ≤ endpoint := by unfold endpoint; positivity [c.positiveNorm]
  have hMass := square02_mass_real hr hN he hu hpr hZ
  have hFee := square02_fee_real row hpr
  have hMass' : c.starNormProgression c.VV (q^2) ≤ (1+eps)*(squareMassFee02 row q:ℝ)/scale02+endpoint := by
    have h := (mul_le_mul_of_nonneg_right (show 1 ≤ 1+eps by linarith) (show (0:ℝ) ≤ (squareMassFee02 row q:ℝ)/scale02 by positivity))
    refine hMass.trans (add_le_add ?_ le_rfl)
    rw [mul_div_assoc]
    simp only [one_mul] at h
    exact hFee.trans h
  unfold squareFee02
  split
  · rename_i hR
    let D := (safe02Price logs02 row.root (q*q) (q*(q-1)) (2*l) false:ℝ)/priceScale
    let price := ceilNat (scale02*(priceScale+safe02Price logs02 row.root (q*q) (q*(q-1)) (2*l) false)) (priceScale*q*(q-1))
    have hU := very_short_mark_upper G hr hN he hl hu hpr (a:=2) (by decide) (prime_above02 hpr hZ) hNq (by simpa [pow_two] using hR) htable
    have hφ : (q^2).totient=q*(q-1) := by rw [Nat.totient_prime_pow hpr (by decide)]; simp
    rw [hφ,Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,Nat.cast_one,pow_two] at hU
    have hD : 0 ≤ D := by unfold D; positivity
    have hprice : c.starNormProgression c.VV (q^2) ≤ (1+eps)*(price:ℝ)/scale02 := by
      have hceil := ceilNat_le_real (scale02*(priceScale+safe02Price logs02 row.root (q*q) (q*(q-1)) (2*l) false))
        (priceScale*q*(q-1)) (by positivity [priceScale_pos,hpr.pos,Nat.sub_pos_of_lt hpr.one_lt])
      have hreal : (1+D)/((q:ℝ)*((q:ℝ)-1)) ≤ (price:ℝ)/scale02 := by
        unfold D price
        apply (le_div_iff₀ (by norm_num [scale02])).mpr
        push_cast [Nat.cast_sub hpr.one_lt.le] at hceil
        convert hceil using 1 <;> field_simp [priceScale_real_pos.ne',hqpos.ne',show (q:ℝ)-1≠0 by linarith] <;> ring
      have hmul := mul_nonneg hD hE
      have hh : c.starNormProgression c.VV (q^2) ≤ (1+D+eps)/((q:ℝ)*((q:ℝ)-1)) := by simpa [pow_two,D,eps] using hU
      have hnum : 1+D+eps ≤ (1+eps)*(1+D) := by nlinarith only [hmul]
      calc
        _ ≤ ((1+eps)*(1+D))/((q:ℝ)*((q:ℝ)-1)) := hh.trans (div_le_div_of_nonneg_right hnum (by positivity))
        _ ≤ (1+eps)*((price:ℝ)/scale02) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hreal (by positivity)
        _ = _ := by ring
    have hprice' := hprice.trans (le_add_of_nonneg_right hEnd)
    rcases le_total (squareMassFee02 row q) price with h|h
    · rw [show min (squareMassFee02 row q) (ceilNat _ _)=squareMassFee02 row q from min_eq_left h]
      exact hMass'
    · rw [show min (squareMassFee02 row q) (ceilNat _ _) = price from min_eq_right h]
      exact hprice'
  · exact hMass'

end Second.Early

