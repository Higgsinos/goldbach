import Second.Early.VeryShortCount

/-! Each actual prime is charged against the directed fee on its
original entry. For squares the primitive and residue prices are
compared before multiplication by the true square coefficient. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def oneFee02 (row : Row02) (q l : ℕ) : ℕ :=
  if q ≤ row.y then ceilNat (scale02*(priceScale+safe02Price logs02 row.root q (q-1) l false))
    (priceScale*(q-1)) else 0

def squareMassFee02 (row : Row02) (q : ℕ) : ℕ := ceilNat (scale02*(row.left+1)) (20*q*(q-1))

def squareFee02 (row : Row02) (q l : ℕ) : ℕ :=
  if q*q ≤ row.root then min (squareMassFee02 row q)
    (ceilNat (scale02*(priceScale+safe02Price logs02 row.root (q*q) (q*(q-1)) (2*l) false))
      (priceScale*q*(q-1))) else squareMassFee02 row q

theorem list_price_bound (P : Finset (ℕ×ℕ)) (F : Finset ℕ) (g : ℕ×ℕ → ℝ) (f : ℕ → ℝ)
    (hg : ∀ p∈P,0 ≤ g p) (hcover : ∀ q∈F,∃ p∈P,p.1=q)
    (hpoint : ∀ q∈F,∀ p∈P,p.1=q → f q ≤ g p) :
    (∑ q∈F,f q) ≤ ∑ p∈P,g p := by
  have hq (q : ℕ) (hq : q∈F) : f q ≤ ∑ p∈P.filter (fun p => p.1=q),g p := by
    obtain ⟨p,hp,he⟩ := hcover q hq
    exact (hpoint q hq p hp he).trans (single_le_sum (fun t ht => hg t (mem_filter.mp ht).1) (mem_filter.mpr ⟨hp,he⟩))
  refine (sum_le_sum hq).trans ?_
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [sum_ite_eq]
  split <;> first | exact hg p hp | exact le_rfl

theorem very_short_ordinary_point (G : GRH) {N q l : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16)
    (hq : q∈activeBand N Z02 (cellY02 row)) (htable : (q,l)∈primes02) :
    let c := actualCell02 N row hr hN hu
    c.starNormProgression c.VV q ≤ (1+eh 16384*((3/2)*log N)/(vacant (r Z02) ∅))*(oneFee02 row q l:ℝ)/scale02 := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  let eps := eh 16384*((3/2)*log N)/(vacant (r Z02) ∅)
  obtain ⟨ha,hY⟩ := mem_filter.mp hq
  obtain ⟨_,hpr,hNq,hZ⟩ := mem_filter.mp ha
  have hqpos : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
  have hlarge : 11 ≤ q := by
    have h := (lt_log_iff_exp_lt hqpos).mp hZ
    rw [show exp Z02=7 by unfold Z02; rw [exp_log (by norm_num : (0:ℝ)<7)]] at h
    have h' : 7<q := by exact_mod_cast h
    by_contra! hn
    interval_cases q <;> norm_num at hpr
  have hqY : q ≤ row.y := by
    have he := (log_le_iff_le_exp hqpos).mp hY
    have hh := he.trans_lt (y02_exp hr).2
    have hq' : q<row.y+1 := by exact_mod_cast hh
    omega
  have hqR := hqY.trans (geometry02_checked hr).2.2.2.1
  have hU := very_short_mark_upper G hr hN he hl hu hpr (a:=1) (by decide) hlarge hNq (by simpa using hqR) htable
  rw [pow_one,one_mul,Nat.totient_prime hpr,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hU
  let D := (safe02Price logs02 row.root q (q-1) l false:ℝ)/priceScale
  have hD : 0 ≤ D := by unfold D; positivity
  have heps : 0 ≤ eps := by unfold eps eh; rw [vacant02]; positivity
  have hE := mul_nonneg hD heps
  have hw : c.starNormProgression c.VV q ≤ (1+D+eps)/((q:ℝ)-1) := hU
  have hd : 0<priceScale*(q-1) := Nat.mul_pos priceScale_pos (by omega)
  have hceil := ceilNat_le_real (scale02*(priceScale+safe02Price logs02 row.root q (q-1) l false)) (priceScale*(q-1)) hd
  have hprice : (1+D)/((q:ℝ)-1) ≤ (oneFee02 row q l:ℝ)/scale02 := by
    unfold oneFee02
    rw [ite_eq_left hqY]
    apply (le_div_iff₀ (by norm_num [scale02])).mpr
    push_cast [Nat.cast_sub hpr.one_lt.le] at hceil
    unfold D
    convert hceil using 1 <;> field_simp [priceScale_real_pos.ne',show (q:ℝ)-1≠0 by linarith] <;> ring
  calc
    _ ≤ ((1+eps)*(1+D))/((q:ℝ)-1) := hw.trans (div_le_div_of_nonneg_right (by nlinarith only [hE]) (by linarith))
    _ ≤ (1+eps)*((oneFee02 row q l:ℝ)/scale02) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by ring

end Second.Early
