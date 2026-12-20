import Second.Early.VeryShortSquare

/-! The finite ordinary and square fees are read on the genuine active
primes. All large square endpoints use the same prime-base count as the
signed restoration. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def ordinaryBook02 (row : Row02) : ℕ := ∑ p∈primes02.toFinset,oneFee02 row p.1 p.2

def squareBook02 (row : Row02) : ℕ := ∑ p∈primes02.toFinset,squareFee02 row p.1 p.2*(if row.y<p.1 then 2 else 1)

def tailBook02 (row : Row02) : ℕ := if 1500<row.endRoot then ceilNat (scale02*(row.left+1)) 30000 else 0

theorem actual_ordinary02 (G : GRH) {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) :
    let c := actualCell02 N row hr hN hu
    (∑ q∈activeBand N c.Z c.Y,c.starNormProgression c.VV q) ≤ (1+eh 16384*((3/2)*log N)/(vacant (r Z02) ∅))*(ordinaryBook02 row:ℝ)/scale02 := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  let eps := eh 16384*((3/2)*log N)/(vacant (r Z02) ∅)
  let F := activeBand N c.Z c.Y
  let g := fun p : ℕ×ℕ => (1+eps)*(oneFee02 row p.1 p.2:ℝ)/scale02
  have hE : 0 ≤ eps := by unfold eps eh; rw [vacant02]; positivity
  have hcover (q : ℕ) (hq : q∈F) : ∃ p∈primes02.toFinset,p.1=q := by
    obtain ⟨ha,hY⟩ := mem_filter.mp hq
    obtain ⟨_,hp,_,hZ⟩ := mem_filter.mp ha
    have hpos : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hq' := ((log_le_iff_le_exp hpos).mp hY).trans_lt (y02_exp hr).2
    have hcast : q<row.y+1 := by exact_mod_cast hq'
    have hy := (geometry02_checked hr).2.2.2.2.1
    obtain ⟨l,hl⟩ := primes02_complete hp (prime_above02 hp hZ) (by omega)
    exact ⟨(q,l),List.mem_toFinset.mpr hl,rfl⟩
  have hpoint (q : ℕ) (hq : q∈F) (p : ℕ×ℕ) (hp : p∈primes02.toFinset) (he' : p.1=q) :
      c.starNormProgression c.VV q ≤ g p := by
    obtain ⟨q',l⟩ := p
    change q'=q at he'
    subst q'
    exact very_short_ordinary_point G hr hN he hl hu hq (List.mem_toFinset.mp hp)
  have h := list_price_bound primes02.toFinset F g (c.starNormProgression c.VV) (by intro p hp; unfold g; positivity) hcover hpoint
  change _ ≤ _
  refine h.trans_eq ?_
  unfold g ordinaryBook02
  simp only [Nat.cast_sum,←sum_div,←mul_sum]
  rfl

theorem actual_square02 (G : GRH) {N : ℕ} {row : Row02} (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16 ≤ log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) :
    let c := actualCell02 N row hr hN hu
    (∑ q∈activePrimes N c.Z,(1-factorCost c.θ c.M c.Y q)*c.starNormProgression c.VV (q^2)) ≤ (1+eh 16384*((3/2)*log N)/(vacant (r Z02) ∅))*(squareBook02 row:ℝ)/(2*scale02)+
      (tailBook02 row:ℝ)/scale02+(baseCount N:ℝ)*(2*(log N/4)/c.Bstar) := by
  dsimp only
  let c := actualCell02 N row hr hN hu
  let eps := eh 16384*((3/2)*log N)/(vacant (r Z02) ∅)
  let endpoint := 2*(log N/4)/c.Bstar
  let A := fun q : ℕ => 1-factorCost c.θ c.M c.Y q
  let F := (activePrimes N c.Z).filter (fun q => q^2 ≤ N)
  let P := F.filter (fun q => q ≤ 1500)
  let T := F.filter (fun q => ¬q ≤ 1500)
  let g := fun p : ℕ×ℕ => (1+eps)*(squareFee02 row p.1 p.2:ℝ)*(if row.y<p.1 then 2 else 1)/(2*scale02)
  have hE : 0 ≤ eps := by unfold eps eh; rw [vacant02]; positivity
  have hEnd : 0 ≤ endpoint := by unfold endpoint; positivity [c.positiveNorm]
  have hA (q : ℕ) : 0 ≤ A q ∧ A q ≤ 1 := by
    obtain ⟨h,h'⟩ := factorCost_bounds c.theta_nonneg c.theta_max q
    unfold A
    constructor <;> linarith
  have hF (q : ℕ) (hq : q∈F) : q.Prime ∧ c.Z<log q ∧ q^2 ≤ N := by
    obtain ⟨ha,hpow⟩ := mem_filter.mp hq
    obtain ⟨_,hp,_,hz⟩ := mem_filter.mp ha
    exact ⟨hp,hz,hpow⟩
  have hsum : (∑ q∈activePrimes N c.Z,A q*c.starNormProgression c.VV (q^2))=∑ q∈F,A q*c.starNormProgression c.VV (q^2) := by
    unfold F
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hs : q^2 ≤ N
    · simp [hs]
    · have h := star_square_outside (Z:=c.Z) (lt_of_not_ge hs) c.VV
      simp [hs,Cell.starNormProgression,h]
  have hcover (q : ℕ) (hq : q∈P) : ∃ p∈primes02.toFinset,p.1=q := by
    obtain ⟨hq,h1500⟩ := mem_filter.mp hq
    obtain ⟨hp,hz,_⟩ := hF q hq
    obtain ⟨l,hl⟩ := primes02_complete hp (prime_above02 hp hz) h1500
    exact ⟨(q,l),List.mem_toFinset.mpr hl,rfl⟩
  have hpoint (q : ℕ) (hq : q∈P) (p : ℕ×ℕ) (hp : p∈primes02.toFinset) (he' : p.1=q) :
      A q*c.starNormProgression c.VV (q^2)-endpoint ≤ g p := by
    obtain ⟨q',l⟩ := p
    change q'=q at he'
    subst q'
    have hqF := (mem_filter.mp hq).1
    have hqa := (mem_filter.mp hqF).1
    have hpr := (hF q hqF).1
    have hb := square02_point G hr hN he hl hu hqa (List.mem_toFinset.mp hp)
    let w := (1+eps)*(squareFee02 row q l:ℝ)/scale02
    have hw : 0 ≤ w := by unfold w; positivity
    have hb' : c.starNormProgression c.VV (q^2) ≤ w+endpoint := hb
    have ha := mul_le_mul_of_nonneg_left hb' (hA q).1
    by_cases hqY : q ≤ row.y
    · have hY : log (q:ℝ) ≤ c.Y := by
        have hh : (q:ℝ) ≤ row.y := by exact_mod_cast hqY
        exact (log_le_iff_le_exp (by exact_mod_cast hpr.pos : (0:ℝ)<q)).mpr (hh.trans (y02_exp hr).1)
      have hM : c.M=c.Y := rfl
      have hA' : A q ≤ 1/2 := by unfold A factorCost; rw [hM,ite_eq_left hY]; unfold cPlus; linarith [c.theta_nonneg]
      have hh := mul_le_mul_of_nonneg_right hA' (add_nonneg hw hEnd)
      change _ ≤ (1+eps)*(squareFee02 row q l:ℝ)*(if row.y<q then 2 else 1)/(2*scale02)
      rw [ite_eq_right (by omega : ¬ row.y<q)]
      have hEq : (1+eps)*(squareFee02 row q l:ℝ)*(1:ℝ)/(2*scale02)=w/2 := by unfold w; ring
      rw [hEq]
      linarith only [ha,hh,hEnd]
    · have hh := mul_le_mul_of_nonneg_right (hA q).2 (add_nonneg hw hEnd)
      change _ ≤ (1+eps)*(squareFee02 row q l:ℝ)*(if row.y<q then 2 else 1)/(2*scale02)
      rw [ite_eq_left (by omega : row.y<q)]
      have hEq : (1+eps)*(squareFee02 row q l:ℝ)*(2:ℝ)/(2*scale02)=w := by unfold w; ring
      rw [hEq]
      linarith only [ha,hh]
  have hsmall := list_price_bound primes02.toFinset P g (fun q=>A q*c.starNormProgression c.VV (q^2)-endpoint)
    (by intro p hp; unfold g; positivity) hcover hpoint
  have hgsum : (∑ p∈primes02.toFinset,g p)=(1+eps)*(squareBook02 row:ℝ)/(2*scale02) := by
    unfold g squareBook02
    rw [Nat.cast_sum,mul_sum,sum_div]
    apply sum_congr rfl
    intro p hp
    push_cast
    split <;> ring
  rw [hgsum,sum_sub_distrib,sum_const,nsmul_eq_mul] at hsmall
  have htail : (∑ q∈T,(A q*c.starNormProgression c.VV (q^2)-endpoint)) ≤ (tailBook02 row:ℝ)/scale02 := by
    by_cases htail : 1500<row.endRoot
    · have ht (q : ℕ) (hq : q∈T) : q.Prime ∧ (1501:ℝ) ≤ q := by
        obtain ⟨ha,hlarge⟩ := mem_filter.mp hq
        exact ⟨(hF q ha).1,by exact_mod_cast (show 1501 ≤ q by omega)⟩
      have hprime := prime_square_tail T (by norm_num : (2:ℝ)<1501) ht
      have hbound (q : ℕ) (hq : q∈T) : A q*c.starNormProgression c.VV (q^2)-endpoint ≤ ((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1)) := by
        obtain ⟨hqa,hlarge⟩ := mem_filter.mp hq
        have hpr := (hF q hqa).1
        have hq1 : (1:ℝ)<q := by exact_mod_cast hpr.one_lt
        have h := square02_mass_real hr hN he hu hpr (hF q hqa).2.1
        let w := ((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1))
        have hw : 0 ≤ w := by unfold w; positivity
        have hh := (mul_le_mul_of_nonneg_left h (hA q).1).trans (mul_le_of_le_one_left (add_nonneg hw hEnd) (hA q).2)
        linarith only [hh]
      have hcalc : (∑ q∈T,((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1))) ≤ ((row.left+1:ℕ):ℝ)/30000 := by
        have h := mul_le_mul_of_nonneg_left hprime (show 0 ≤ ((row.left+1:ℕ):ℝ)/20 by positivity)
        rw [mul_sum] at h
        have heq : (∑ q∈T,((row.left+1:ℕ):ℝ)/(20*(q:ℝ)*((q:ℝ)-1)))=∑ q∈T,((row.left+1:ℕ):ℝ)/20*(1/((q:ℝ)*((q:ℝ)-1))) := by
          apply sum_congr rfl
          intro q hq
          have hq0 : (0:ℝ)<q := by exact_mod_cast (ht q hq).1.pos
          have hq1 : (1:ℝ)<q := by exact_mod_cast (ht q hq).1.one_lt
          field_simp [hq0.ne',show (q:ℝ)-1≠0 by linarith]
        rw [heq]
        exact h.trans (by norm_num; linarith [Nat.cast_nonneg (α:=ℝ) row.left])
      have hpay := ceilNat_le_real (scale02*(row.left+1)) 30000 (by decide)
      unfold tailBook02
      rw [ite_eq_left htail]
      refine ((sum_le_sum hbound).trans hcalc).trans ?_
      apply (le_div_iff₀ (by norm_num [scale02])).mpr
      push_cast at hpay
      convert hpay using 1 <;> push_cast <;> ring
    · have hEmpty : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hqa,hlarge⟩ := mem_filter.mp hq
        have hpow := (hF q hqa).2.2
        have hh := (Nat.le_sqrt'.mpr hpow).trans (upper02_sqrt hr hN hu)
        omega
      rw [hEmpty,sum_empty]
      unfold tailBook02
      rw [ite_eq_right htail]
      positivity
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at htail
  have hcard : (P.card:ℝ)+(T.card:ℝ) ≤ baseCount N := by
    have hs : F⊆(Icc 1 N.sqrt).filter Nat.Prime := by
      intro q hq
      obtain ⟨hp,_,hsq⟩ := hF q hq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt'.mpr hsq⟩,hp⟩
    have hh := card_le_card hs
    have he : P.card+T.card=F.card := card_filter_add_card_filter_not (s:=F) (fun q => q ≤ 1500)
    rw [←he] at hh
    exact_mod_cast hh
  have hsum' : (∑ q∈F,A q*c.starNormProgression c.VV (q^2))=
      (∑ q∈P,A q*c.starNormProgression c.VV (q^2))+(∑ q∈T,A q*c.starNormProgression c.VV (q^2)) := (sum_filter_add_sum_filter_not F (fun q=>q ≤ 1500) _).symm
  have hC := mul_le_mul_of_nonneg_right hcard hEnd
  change (∑ q∈activePrimes N c.Z,A q*c.starNormProgression c.VV (q^2)) ≤ _
  rw [hsum,hsum']
  nlinarith only [hsmall,htail,hC]

end Second.Early


