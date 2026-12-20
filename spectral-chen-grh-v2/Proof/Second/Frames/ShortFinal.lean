import Second.Frames.ShortActual
import Second.Early.ShortBesselRead
import Second.Frames.MiddleExactRead

/-! The eight nonzero Fourier blocks of the four-prime base. Finite
coefficient identities are computed in the rationals and then read in
the real character-moment inequalities. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private abbrev p₃ : shortBase := ⟨3,by simp [shortBase]⟩

def shortBlockSet (i : Fin 8) : Finset shortBase :=
  univ.filter fun p=>p.val∣(shortBlockAt i).k

def shortBlockKey (t : Finset shortBase) : Fin 8 :=
  ⟨((List.finRange 8).findIdx fun i=>decide (shortBlockSet i=t))%8,Nat.mod_lt _ (by decide)⟩

theorem shortBlockKey_read (i : Fin 8) : shortBlockKey (shortBlockSet i)=i := by
  fin_cases i <;> decide +kernel

theorem shortBlockSet_level (i : Fin 8) : level (blockPrimes (shortBlockSet i))=(shortBlockAt i).k := by
  fin_cases i <;> decide +kernel

theorem shortBlockSet_three (i : Fin 8) : p₃∈shortBlockSet i := by
  fin_cases i <;> decide +kernel

theorem shortBlockSet_injective : Function.Injective shortBlockSet := by
  intro i j h
  simpa only [shortBlockKey_read] using congrArg shortBlockKey h

theorem shortBlockSet_all : ((univ : Finset shortBase).powerset.filter fun t=>p₃∈t)=
    univ.image shortBlockSet := by decide +kernel

theorem shortBlock_zero {t : Finset shortBase} (h : p₃∉t) : blockWeight t=0 := by
  unfold blockWeight
  have hp : p₃∈(univ\t) := mem_sdiff.mpr ⟨mem_univ _,h⟩
  rw [prod_eq_zero hp (by norm_num [p₃]),mul_zero]

def blockCoeffRat (t : Finset shortBase) : ℚ :=
  (∏ p∈t,1/((p.val:ℚ)-2)) * (∏ p∈(univ\t),((p.val:ℚ)-3)/((p.val:ℚ)-2))*
    (∏ p∈blockPrimes t,(p-1):ℕ)

theorem blockCoeffRat_real (t : Finset shortBase) : (blockCoeffRat t:ℝ)=
    blockWeight t*((level (blockPrimes t)).totient:ℝ) := by
  unfold blockCoeffRat blockWeight
  rw [card_level (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))]
  push_cast
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.totient_prime (shortBase_primes p (blockPrimes_subset _ hp))]

theorem short_block_coeff (i : Fin 8) : blockWeight (shortBlockSet i)*
    ((level (blockPrimes (shortBlockSet i))).totient:ℝ)=((shortBlockAt i).weight:ℝ) := by
  rw [←blockCoeffRat_real]
  have h : blockCoeffRat (shortBlockSet i)=(shortBlockAt i).weight := by
    fin_cases i <;> decide +kernel
  rw [h]

def supportData (s : Finset ℕ) : Finset (ℕ×ℕ) :=
  (univ : Finset s).powerset.image fun t=>(level (blockPrimes t),supportMultiplicity t)

theorem short_support_image (i : Fin 8) : supportData (blockPrimes (shortBlockSet i))=
    (shortBlockAt i).conductors.toFinset := by fin_cases i <;> decide +kernel

theorem short_support_injective (i : Fin 8) : Set.InjOn (fun t : Finset (blockPrimes (shortBlockSet i))=>
    (level (blockPrimes t),supportMultiplicity t)) ↑((univ : Finset (blockPrimes (shortBlockSet i))).powerset) := by
  intro a ha b hb heq
  have hp (t : Finset (blockPrimes (shortBlockSet i))) : (level (blockPrimes t)).primeFactors=blockPrimes t :=
    Nat.primeFactors_prod (fun p hp=>shortBase_primes p (blockPrimes_subset _ (blockPrimes_subset _ hp)))
  have hlev := congrArg Prod.fst heq
  have hpr := congrArg Nat.primeFactors hlev
  rw [hp a,hp b] at hpr
  exact image_injective Subtype.val_injective hpr

theorem short_conductors_nodup (i : Fin 8) : (shortBlockAt i).conductors.Nodup := by fin_cases i <;> decide +kernel

theorem short_conductors_count (i : Fin 8) : ((shortBlockAt i).conductors.map Prod.snd).sum=
    (level (blockPrimes (shortBlockSet i))).totient := by
  rw [card_level (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))]
  fin_cases i <;> decide +kernel

theorem short_conductors_pos (i : Fin 8) (p : ℕ×ℕ) (hp : p∈(shortBlockAt i).conductors) : 0< p.1 := by
  have h : ∀ f∈(shortBlockAt i).conductors,0<f.1 := by fin_cases i <;> decide +kernel
  exact h p hp

theorem short_log_read {n : ℕ} (hn : 0< n) : log (n:ℝ)≤(shortLog n:ℝ) := by
  unfold shortLog
  push_cast
  exact middleLog_read hn

def shortBlockMoment (r : ShortBesselRow) (power : ℕ) (t : Finset shortBase) : ℝ :=
  if p₃∈t then if power=2 then (r.R2 (shortBlockKey t):ℝ) else (r.R4 (shortBlockKey t):ℝ)
  else ((r.C:ℝ)+(r.H:ℝ)*log 1155)^(power/2)

theorem shortBlockMoment_nonneg (r : ShortBesselRow) (power : ℕ) (t : Finset shortBase) :
    0≤ shortBlockMoment r power t := by
  unfold shortBlockMoment
  split_ifs <;> simp only [R2,R4,C,H] <;> push_cast <;> positivity

theorem short_cast_map_sum {α : Type*} (xs : List α) (f : α→ℚ) :
    (((xs.map f).sum:ℚ):ℝ)=(xs.map (fun a=>(f a:ℝ))).sum := by
  simp only [Rat.cast_list_sum,List.map_map]
  rfl

theorem short_cast_map_prod {α : Type*} (xs : List α) (f : α→ℚ) :
    (((xs.map f).prod:ℚ):ℝ)=(xs.map (fun a=>(f a:ℝ))).prod := by
  simp only [Rat.cast_list_prod,List.map_map]
  rfl

theorem short_mean_bound (r : ShortBesselRow) (i : Fin 8) (power : ℕ) :
    (∑ ψ : DirichletCharacter ℂ (level (blockPrimes (shortBlockSet i))),
      ((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
    ((level (blockPrimes (shortBlockSet i))).totient:ℝ)*(r.mean i power:ℝ) := by
  have hC : 0≤(r.C:ℝ) := by unfold C;push_cast;positivity
  have hH : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have h:=baseMoment_support (s:=blockPrimes (shortBlockSet i)) hC hH
    (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp)) power
  refine h.trans ?_
  have he : (∑ t∈(univ : Finset (blockPrimes (shortBlockSet i))).powerset,
      (supportMultiplicity t:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (level (blockPrimes t):ℝ))^power)=
      ∑ f∈supportData (blockPrimes (shortBlockSet i)),(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (f.1:ℝ))^power := by
    unfold supportData
    rw [sum_image (short_support_injective i)]
  rw [he,short_support_image]
  have hl : ∑ f∈(shortBlockAt i).conductors.toFinset,(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (f.1:ℝ))^power≤
      ∑ f∈(shortBlockAt i).conductors.toFinset,(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*(shortLog f.1:ℝ))^power := by
    apply sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (add_nonneg hC (mul_nonneg hH (log_natCast_nonneg _))) _ power
    exact add_le_add_right (mul_le_mul_of_nonneg_left (short_log_read (short_conductors_pos i f (List.mem_toFinset.mp hf))) hH) _
  refine hl.trans_eq ?_
  unfold mean
  dsimp only
  rw [short_conductors_count,Rat.cast_div,short_cast_map_sum]
  push_cast
  rw [List.sum_toFinset _ (short_conductors_nodup i)]
  have hpos : 0<(level (blockPrimes (shortBlockSet i))).totient := Nat.totient_pos.mpr (level_pos (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp)))
  field_simp [show ((level (blockPrimes (shortBlockSet i))).totient:ℝ)≠0 by exact_mod_cast hpos.ne']

end
end Second.Frames

/-! Transfer of the checked conductor moments and the nonzero Fourier
block list to a reader of the actual Gram estimate. -/
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem short_blockMoment_read (r : ShortBesselRow) (hr : r.good) (power : ℕ) (hp : power=2∨power=4) (t : Finset shortBase) :
    (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
      ((level (blockPrimes t)).totient:ℝ)*(shortBlockMoment r power t)^2 := by
  have hB : 0≤(r.C:ℝ) := by unfold C;push_cast;positivity
  have hJ : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have hk : 0< level (blockPrimes t) := level_pos (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))
  have hφ : 0<((level (blockPrimes t)).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  by_cases h₃ : (⟨3,by simp [shortBase]⟩ : shortBase)∈t
  · have ht : t∈((univ : Finset shortBase).powerset.filter fun s=>(⟨3,by simp [shortBase]⟩ : shortBase)∈s):=mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h₃⟩
    rw [shortBlockSet_all] at ht
    obtain ⟨i,_,rfl⟩:=mem_image.mp ht
    have h :=short_mean_bound r i power
    have hsum : 0≤∑ ψ : DirichletCharacter ℂ (level (blockPrimes (shortBlockSet i))),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power := by
      exact sum_nonneg fun _ _=>pow_nonneg (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) _
    have hm : 0≤(r.mean i power:ℝ) := nonneg_of_mul_nonneg_right (hsum.trans h) hφ
    have hroot : √(r.mean i power:ℝ)≤ shortBlockMoment r power (shortBlockSet i) := by
      unfold shortBlockMoment
      rw [if_pos h₃,shortBlockKey_read]
      rcases hp with rfl|rfl
      · simp only [if_true];exact r.moment2_read hr i hm
      · simp only [show (4:ℕ)≠2 by decide,if_false];exact r.moment4_read hr i hm
    have hsq :=pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
    rw [sq_sqrt hm] at hsq
    exact h.trans (mul_le_mul_of_nonneg_left hsq hφ.le)
  · have hlev : level (blockPrimes t)≤1155 := by
      have h:=block_level_dvd t
      rw [shortBase_level] at h
      exact Nat.le_of_dvd (by decide) h
    have hsum : (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
        (∑ _ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log 1155)^power) := by
      apply sum_le_sum
      intro ψ hψ
      have hc :=Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level hk
      have hcl :=(Nat.le_of_dvd hk ψ.conductor_dvd_level).trans hlev
      have hlog:=log_le_log (by exact_mod_cast hc) (by exact_mod_cast hcl : (ψ.conductor:ℝ)≤1155)
      exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) _) _
    refine hsum.trans_eq ?_
    letI : NeZero (level (blockPrimes t)):=⟨hk.ne'⟩
    rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    unfold shortBlockMoment
    rw [if_neg h₃]
    rcases hp with rfl|rfl <;> norm_num <;> try ring <;> simp

theorem short_cost_blocks (r : ShortBesselRow) (l : ℕ) :
    fullBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) ((r.b:ℝ)-2*r.Y) (shortBlockMoment r 2) (shortBlockMoment r 4) l=
    ∑ i : Fin 8,((shortBlockAt i).weight:ℝ)*
      √((r.S:ℝ)+(r.T:ℝ)*exp ((r.b:ℝ)-2*r.Y)/(((shortBlockAt i).k:ℕ)*l))*
      middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l) := by
  unfold fullBlockCost
  rw [←sum_filter_add_sum_filter_not (s:=(univ : Finset shortBase).powerset) (p:=fun t=>(⟨3,by simp [shortBase]⟩ : shortBase)∈t)]
  have hz : (∑ t∈(univ : Finset shortBase).powerset.filter (fun t=>(⟨3,by simp [shortBase]⟩ : shortBase)∉t),
      blockWeight t*((level (blockPrimes t)).totient:ℝ)*√((r.S:ℝ)+(r.T:ℝ)*exp ((r.b:ℝ)-2*r.Y)/((level (blockPrimes t):ℝ)*l))*
        middleP (r.H:ℝ) (shortBlockMoment r 2 t) (shortBlockMoment r 4 t) (log l))=0 := by
    apply sum_eq_zero
    intro t ht
    rw [shortBlock_zero (mem_filter.mp ht).2]
    simp
  rw [hz,add_zero,shortBlockSet_all,sum_image shortBlockSet_injective.injOn]
  apply sum_congr rfl
  intro i hi
  rw [short_block_coeff,shortBlockSet_level]
  simp only [shortBlockMoment,if_pos (shortBlockSet_three i),shortBlockKey_read,if_true,show (4:ℕ)≠2 by decide,if_false]

end
end Second.Frames

/-! Upper readings of the directed Gram-entry prices. The polynomial
uses the common logarithm bound before the square root and the
nonnegative variance correction. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
open SpectralChen.Resolvent.Finite (prec prec_pos)
open SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 2000000

variable (r : ShortBesselRow)

theorem short_wave_read (h : r.geometry) : exp ((r.b:ℝ)-2*r.Y)≤(r.wave:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_,_,_,_,_,hneg0,_,_,_,_⟩:=h
  have hneg :=negLower_le (r.hi-50*r.iy) (b:=400) (by decide)
  have he : ((r.hi-50*r.iy:ℕ):ℝ)/400=(r.b:ℝ)-2*r.Y := by
    unfold b Y
    push_cast [Nat.cast_sub hh]
    ring
  have h' : (negLower (r.hi-50*r.iy) 400:ℝ)*exp ((r.b:ℝ)-2*r.Y)≤ prec := by
    norm_num only [Nat.cast_ofNat] at hneg
    rw [neg_div,he,exp_neg] at hneg
    exact (le_div_iff₀ (exp_pos _)).mp (by simpa [div_eq_mul_inv] using hneg)
  unfold wave
  have hbound : exp ((r.b:ℝ)-2*r.Y)≤(prec:ℝ)/(negLower (r.hi-50*r.iy) 400:ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hneg0)).mpr (by simpa [mul_comm] using h')
  refine hbound.trans ?_
  simpa using shortUp_read ((prec:ℚ)/negLower (r.hi-50*r.iy) 400)

theorem short_middleP_read (i : Fin 8) (l : ℕ) (hl : 0< l)
    (hvar : (r.R2 i)^2≤ r.R4 i) :
    middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l)≤
      ((259*(r.R4 i+2*r.R2 i*(r.H*shortLog l)+(r.H*shortLog l)^2)+1296*r.H*(r.R2 i+r.H*shortLog l)+1884*r.H^2)/1000:ℚ) := by
  let J:ℝ:=r.H
  let A:ℝ:=r.R2 i
  let B:ℝ:=r.R4 i
  let x:=J*log l
  let y:=J*(shortLog l:ℝ)
  have hJ : 0≤ J := by unfold J H;push_cast;positivity
  have hA : 0≤ A := by unfold A R2;push_cast;positivity
  have hx : 0≤ x := mul_nonneg hJ (log_natCast_nonneg _)
  have hxy : x≤ y := mul_le_mul_of_nonneg_left (short_log_read hl) hJ
  have hvar' : A^2≤ B := by unfold A B;exact_mod_cast hvar
  have hp : x^2≤ y^2 := pow_le_pow_left₀ hx hxy 2
  unfold middleP Moment.price
  rw [max_eq_right (sub_nonneg.mpr hvar')]
  change 0.259*(A+x)^2+1.296*(A+x)*J+1.884*J^2+0.259*(B-A^2)≤_
  push_cast
  change _≤(259*(B+2*A*y+y^2)+1296*J*(A+y)+1884*J^2)/1000
  nlinarith only [hp,mul_le_mul_of_nonneg_left hxy hA,mul_le_mul_of_nonneg_left hxy hJ]

theorem short_cost_read (h : r.geometry) (hvar : ∀ i : Fin 8,(r.R2 i)^2≤ r.R4 i) {l : ℕ} (hl : 0< l) :
    fullBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) ((r.b:ℝ)-2*r.Y) (shortBlockMoment r 2) (shortBlockMoment r 4) l≤(r.cost l:ℝ) := by
  rw [short_cost_blocks]
  have hJ : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hβ : 0≤(r.T:ℝ) := by unfold T;push_cast;positivity
  have hW :=short_wave_read r h
  have hsum : (∑ i : Fin 8,((shortBlockAt i).weight:ℝ)*
      √((r.S:ℝ)+(r.T:ℝ)*exp ((r.b:ℝ)-2*r.Y)/(((shortBlockAt i).k:ℕ)*l))*
      middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l))≤∑ i : Fin 8,(r.costTerm l i:ℝ) := by
    apply sum_le_sum
    intro i hi
    have hk : 0<(shortBlockAt i).k := by fin_cases i <;> decide +kernel
    have hw0 : 0≤((shortBlockAt i).weight:ℝ) := by unfold ShortBlock.weight;push_cast;positivity
    have hA : 0≤(r.R2 i:ℝ) := by unfold R2;push_cast;positivity
    have hP :=middleP_nonneg (R₄:=(r.R4 i:ℝ)) hJ hA (log_natCast_nonneg l)
    have hroot : √((r.S:ℝ)+(r.T:ℝ)*exp ((r.b:ℝ)-2*r.Y)/(((shortBlockAt i).k:ℕ)*l))≤
        (shortRootUp (r.S+r.T*r.wave/(l*(shortBlockAt i).k)):ℝ) := by
      have hh : (r.S:ℝ)+(r.T:ℝ)*exp ((r.b:ℝ)-2*r.Y)/(((shortBlockAt i).k:ℕ)*l)≤
          (r.S:ℝ)+(r.T:ℝ)*(r.wave:ℝ)/(l*(shortBlockAt i).k) := by
        push_cast
        rw [mul_comm (l:ℝ)]
        exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hβ) (by positivity)) _
      refine (sqrt_le_sqrt hh).trans ?_
      have hpos : 0≤((r.S+r.T*r.wave/(l*(shortBlockAt i).k):ℚ):ℝ) := by
        push_cast
        exact add_nonneg hσ (div_nonneg (mul_nonneg hβ ((exp_pos _).le.trans hW)) (by positivity))
      have hread:=shortRootUp_read hpos
      push_cast at hread
      exact hread
    have hpoly :=short_middleP_read r i l hl (hvar i)
    push_cast at hpoly
    unfold costTerm
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hroot hw0) hpoly hP (mul_nonneg hw0 ((sqrt_nonneg _).trans hroot))
  refine hsum.trans ?_
  unfold cost
  have h :=shortUp_read (((List.finRange 8).map (r.costTerm l)).sum)
  push_cast at h
  simp only [List.map_map,Function.comp_apply] at h
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at h
  exact h

end
end Second.Frames

/-! Read the complete singleton pair list into the directed rational
certificate. Symmetry of the pair cost is preserved when the ordered
sum is written as twice the sum over the strict lower triangle. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxHeartbeats 2000000

theorem shortEligible_full {W : ℕ} (hW : W<221) : (shortEligible W).toFinset=shortFullPrimes W := by
  ext p
  rw [List.mem_toFinset,shortEligible_spec]
  unfold shortFullPrimes
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,hpr,hLe⟩
    exact ⟨compact_coverage (by omega) (by omega) hpr,hp,hLe⟩
  · rintro ⟨hp,h11,hle⟩
    exact ⟨h11,(compactOddSet_info p (by simp only [compactOddSet,mem_insert];exact Or.inr (Or.inr hp))).1,hle⟩

theorem shortEligible_prefix {U W : ℕ} (hUW : U≤ W) (hW : W<221) :
    (shortEligible U).toFinset=(shortFullPrimes W).filter (fun p=>p≤ U) := by
  rw [←shortEligible_full hW]
  ext p
  constructor
  · intro hp
    obtain ⟨ha,hp',hb⟩:=shortEligible_spec.mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (shortEligible_spec.mpr ⟨ha,hp',hb.trans hUW⟩),hb⟩
  · intro hp
    obtain ⟨hh,hU⟩:=mem_filter.mp hp
    obtain ⟨ha,hp',_⟩:=shortEligible_spec.mp (List.mem_toFinset.mp hh)
    exact List.mem_toFinset.mpr (shortEligible_spec.mpr ⟨ha,hp',hU⟩)

theorem shortEnergy_triangle {P : Finset ℕ} (g : ℕ→ℕ→ℝ) (hg : ∀ p q,g p q=g q p) :
    (∑ p∈P,∑ q∈P.erase p,g p q)=2*(∑ p∈P,∑ q∈P.filter (fun q=>q< p),g p q) := by
  have hsplit (p : ℕ) : P.erase p=(P.filter (fun q=>q< p))∪(P.filter (fun q=>p< q)) := by
    ext q
    simp only [mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨hne,hq⟩
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl ⟨hq,h⟩
      · exact Or.inr ⟨hq,h⟩
    · intro h
      rcases h with ⟨hq,hlt⟩|⟨hq,hgt⟩
      · exact ⟨ne_of_lt hlt,hq⟩
      · exact ⟨ne_of_gt hgt,hq⟩
  have hdis (p : ℕ) : Disjoint (P.filter (fun q=>q< p)) (P.filter (fun q=>p< q)) := disjoint_left.mpr (by intro q h₁ h₂;have h₁':= (mem_filter.mp h₁).2;have h₂':=(mem_filter.mp h₂).2;omega)
  simp_rw [hsplit,sum_union (hdis _),sum_add_distrib]
  have hswap : (∑ p∈P,∑ q∈P.filter (fun q=>p< q),g p q)=(∑ p∈P,∑ q∈P.filter (fun q=>q< p),g p q) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    rw [hg q p]
  rw [hswap]
  ring

variable (r : ShortBesselRow)

theorem shortEnergy_read (h : r.geometry) (hvar : ∀ i : Fin 8,(r.R2 i)^2≤ r.R4 i) :
    shortEnergy ((shortFullPrimes r.W).filter (fun q=>q≤ r.U))
      (fullBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) ((r.b:ℝ)-2*r.Y) (shortBlockMoment r 2) (shortBlockMoment r 4))≤(r.energy:ℝ) := by
  have hW : r.W<221:=by exact h.2.2.2.2.1
  have hUW : r.U≤ r.W:=by exact h.2.2.2.2.2.2.1
  let P:= (shortEligible r.U).toFinset
  let F:=fullBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) ((r.b:ℝ)-2*r.Y) (shortBlockMoment r 2) (shortBlockMoment r 4)
  rw [←shortEligible_prefix hUW hW]
  change shortEnergy P F≤(r.energy:ℝ)
  have hP (p : ℕ) (hp : p∈P) : 3≤ p := by have hh:=(shortEligible_spec.mp (List.mem_toFinset.mp hp)).1;omega
  have hprice (p : ℕ) (hp : 0< p) : F p≤(r.cost p:ℝ) := short_cost_read r h hvar hp
  unfold shortEnergy
  have hfirst : (∑ p∈P,shortLocal p*F p)≤∑ p∈P,shortLocal p*(r.cost p:ℝ) := by
    exact sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left (hprice p (by have hh:=hP p hp;omega)) (shortLocal_nonneg (hP p hp))
  have hpair : (∑ p∈P,∑ q∈P.erase p,shortLocal p*shortLocal q*F (p*q))≤
      ∑ p∈P,∑ q∈P.erase p,shortLocal p*shortLocal q*(r.cost (p*q):ℝ) := by
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro q hq
    have hp':=hP p hp
    have hq':=hP q (mem_erase.mp hq).2
    exact mul_le_mul_of_nonneg_left (hprice (p*q) (Nat.mul_pos (by omega) (by omega))) (mul_nonneg (shortLocal_nonneg hp') (shortLocal_nonneg hq'))
  have hbound :=add_le_add (add_le_add (hprice 1 (by decide)) (mul_le_mul_of_nonneg_left hfirst (by norm_num : (0:ℝ)≤3))) hpair
  refine hbound.trans_eq ?_
  rw [shortEnergy_triangle (g:=fun p q=>shortLocal p*shortLocal q*(r.cost (p*q):ℝ)) (fun p q=>by rw [Nat.mul_comm p q,mul_comm (shortLocal p)])]
  unfold ShortBesselRow.energy
  dsimp only
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,short_cast_map_sum]
  rw [←List.sum_toFinset _ (shortEligible_nodup r.U),←List.sum_toFinset _ (shortEligible_nodup r.U)]
  congr 1
  · congr 1
    apply congrArg (fun x:ℝ=>3*x)
    apply sum_congr rfl
    intro p hp
    unfold shortLocal localFactor
    push_cast
    rfl
  · congr 1
    apply sum_congr rfl
    intro p hp
    rw [←List.sum_toFinset _ ((shortEligible_nodup r.U).filter _)]
    have hs : ((shortEligible r.U).filter (fun q=>decide (q< p))).toFinset=P.filter (fun q=>q< p) := by
      ext q
      simp [P]
    rw [hs]
    apply sum_congr rfl
    intro q hq
    unfold shortLocal localFactor
    push_cast
    rfl

theorem shortG_real (r : ShortBesselRow) : (r.G:ℝ)=1+∑ p∈(shortEligible r.U).toFinset,1/((p:ℝ)-2) := by
  unfold ShortBesselRow.G
  have hmap : (do let a←shortEligible r.U; pure (a:ℚ)) = (shortEligible r.U).map (fun a:ℕ=>(a:ℚ)) := by
    change (shortEligible r.U).flatMap (pure ∘ fun a:ℕ=>(a:ℚ)) = _
    exact List.flatMap_pure_eq_map _ _
  rw [Rat.cast_add,Rat.cast_one,short_cast_map_sum,hmap,List.map_map]
  rw [List.sum_toFinset _ (shortEligible_nodup r.U)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  dsimp
  push_cast
  rfl

theorem shortRatio_read (h : r.geometry) : shortRatio r.U (shortFullPrimes r.W)=((r.base/r.G:ℚ):ℝ) := by
  have hW : r.W<221 := h.2.2.2.2.1
  have hUW : r.U≤r.W := h.2.2.2.2.2.2.1
  rw [Rat.cast_div,shortG_real]
  unfold shortRatio ShortBesselRow.base
  rw [short_cast_map_prod,←shortEligible_prefix hUW hW,←shortEligible_full hW]
  rw [←List.prod_toFinset _ (shortEligible_nodup r.W)]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : (11:ℝ)<p := by exact_mod_cast (shortEligible_spec.mp (List.mem_toFinset.mp hp)).1
  unfold localFactor
  push_cast
  field_simp [show (p:ℝ)-2≠0 by linarith] <;> ring

theorem shortBaseProd_read (h : r.geometry) : shortBaseProd r.W=(r.base:ℝ) := by
  have hW : r.W<221:=h.2.2.2.2.1
  unfold shortBaseProd ShortBesselRow.base
  rw [short_cast_map_prod,←shortEligible_full hW,←List.prod_toFinset _ (shortEligible_nodup r.W)]
  apply prod_congr rfl
  intro p hp
  unfold shortLocal localFactor
  push_cast
  rfl

end
end Second.Frames

/-! The actual finite reflected row is bounded by its checked complete
Bessel price. This reader uses the same cell, cutoff and independent
GRH source as the arithmetic row. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open SpectralChen.Resolvent.Finite (prec prec_pos lower lower_le)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def shortSourceMatches (r : ShortBesselRow) (p : Lower.Row) : Prop :=
  r.lo=p.lo ∧ r.hi=p.hi ∧ r.iz=p.iz ∧ r.iy=p.iy ∧
  r.m=SignedReflection.Reciprocal.Micro.highM p ∧ r.sigma=p.s ∧ r.beta=p.o ∧ r.J=p.t ∧ r.B=p.deficit

instance (r : ShortBesselRow) (p : Lower.Row) : Decidable (shortSourceMatches r p) := by unfold shortSourceMatches;infer_instance

theorem short_reflected_read (G : GRH) (r : ShortBesselRow) (hr : r.good) {p : Lower.Row} (hp : p∈Micro.current)
    (hmatch : shortSourceMatches r p) {N : ℕ} (hN : 0< N) (c : Second.Rows.Cell N)
    (ha : (r.a:ℝ)≤ log N) (hL : log N≤(r.b:ℝ)) (hb : c.b=(r.b:ℝ)) (hZ : c.Z=(r.Z:ℝ)) (hY : c.Y=(r.Y:ℝ))
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z)) : c.F₃≤(r.rowFee:ℝ)/10^10 := by
  obtain ⟨hlo,hhi,hcap,hW0,hWlim,hU,hUW,hUp,hZY,hYb,hWlo,hWhi,hgeo,hExp,hExp2,hNeg,hM0,hσ0,hJ0,hB0⟩:=hr.1
  obtain ⟨hl,hh,hz,hy,hm,hs,ht,hj,hc⟩:=hmatch
  have hgeom :=hr.1
  have hvar : ∀ i : Fin 8,(r.R2 i)^2≤ r.R4 i :=fun i=>(hr.2.1 i).2.2
  have hlr : (r.a:ℝ)=(p.lo:ℝ)/400 := by unfold a;push_cast;rw [hl]
  have hbr : (r.b:ℝ)=(p.hi:ℝ)/400 := by unfold b;push_cast;rw [hh]
  have hzr : (r.Z:ℝ)=(p.iz:ℝ)/16 := by unfold Z;push_cast;rw [hz]
  have hyr : (r.Y:ℝ)=(p.iy:ℝ)/16 := by unfold Y;push_cast;rw [hy]
  have hmr : (r.M:ℝ)=(SignedReflection.Reciprocal.Micro.highM p:ℝ)/2^52 := by unfold M;push_cast;rw [hm]
  have hsr : (r.S:ℝ)=(p.s:ℝ)/10^9 := by unfold ShortBesselRow.S;push_cast;rw [hs]
  have htr : (r.T:ℝ)=(p.o:ℝ)/10^9 := by unfold T;push_cast;rw [ht]
  have hjr : (r.H:ℝ)=(p.t:ℝ)/10^9 := by unfold H;push_cast;rw [hj]
  have hcr : (r.C:ℝ)=(p.deficit:ℝ)/10^9 := by unfold C;push_cast;rw [hc]
  have hzexp : (r.W:ℝ)≤ exp c.Z := by
    have hh:=lower_le r.iz (b:=16) (by decide)
    have he : ((r.W:ℝ)*prec)≤ lower r.iz 16 := by exact_mod_cast hWlo
    rw [hZ]
    unfold Z;push_cast
    exact (mul_le_mul_iff_right₀ prec_pos).mp (by simpa [mul_comm] using he.trans hh)
  have hzexp' : exp c.Z<((r.W:ℝ)+1) := by
    rw [hZ]
    unfold Z;push_cast
    exact_mod_cast exp_lt_integer (a:=r.iz) (b:=16) (n:=r.W+1) (by decide) hWhi
  have hW : ⌊exp c.Z⌋₊=r.W := by
    have h1:=Nat.le_floor hzexp
    have h2 :=(Nat.floor_lt (exp_pos c.Z).le).mpr (show exp c.Z<((r.W+1:ℕ):ℝ) by push_cast;exact hzexp')
    omega
  have h11 : (11:ℝ)≤ exp c.Z := (by exact_mod_cast hW0.le : (11:ℝ)≤ r.W).trans hzexp
  have hZY' : c.Z≤ c.Y-1/16 := by
    rw [hZ,hY];unfold Z Y;push_cast
    have h : (r.iz:ℝ)+1≤ r.iy := by exact_mod_cast hZY
    linarith
  have hb0 : 25/12< c.b := by
    rw [hb];unfold b;push_cast
    have h : (11650:ℝ)≤ r.lo:=by exact_mod_cast hlo
    have h' : (r.lo:ℝ)< r.hi:=by exact_mod_cast hhi
    linarith
  have hM : 0<(r.M:ℝ) := by unfold M;push_cast;positivity
  have hBpos : 0<(r.base:ℝ) := by
    have hV:=short_V_one h11 hW hWlim
    rw [shortBaseProd_read r hgeom] at hV
    have hv:=V_pos 1 (exp c.Z)
    rw [hV] at hv
    by_contra! hn
    exact (not_le_of_gt hv) (div_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
  have hE :=shortExpInv_read (a:=r.lo) (b:=400) (by decide) hExp
  have hE2 :=shortExpInv_read (a:=r.lo) (b:=800) (by decide) hExp2
  have hendpoint : 6*c.b*r.W*exp (-(p.lo:ℝ)/400)/((9/32)/shortBaseProd r.W)≤1e-7 := by
    rw [hb,shortBaseProd_read r hgeom,neg_div,←hlr]
    have he : exp (-(r.a:ℝ))≤(shortExpInv r.lo 400:ℝ) := by simpa [a] using hE
    have hbb : 0≤(r.b:ℝ):=by unfold b;push_cast;positivity
    have hchecked : (r.endpoint:ℝ)≤1e-7 := by
      have h : (r.endpoint:ℝ)≤((1/10^7:ℚ):ℝ) := Rat.cast_le.mpr hr.2.2.1
      norm_num at h ⊢
      exact h
    calc
      _ = 6*(r.b:ℝ)*r.W*exp (-(r.a:ℝ))*((r.base:ℝ)/(9/32)) := by field_simp [hBpos.ne'] <;> ring
      _ ≤ 6*(r.b:ℝ)*r.W*(shortExpInv r.lo 400:ℝ)*((r.base:ℝ)/(9/32)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
      _ = (r.endpoint:ℝ) := by unfold endpoint alpha;push_cast;ring
      _ ≤ _ := hchecked
  have hmain:=short_source_reflected (U:=r.U) (W:=r.W) G hN hp c (hlr ▸ ha) (hbr ▸ hL)
    (hZ.trans hzr) (hY.trans hyr) (hb.trans hbr) hB hb0 hU hUW hWlim h11 hW hZY' (hmr ▸ hM)
    (shortBlockMoment r 2) (shortBlockMoment r 4) (shortBlockMoment_nonneg r 2) (shortBlockMoment_nonneg r 4)
    (fun t=>by simpa only [hcr,hjr] using short_blockMoment_read r hr 2 (Or.inl rfl) t)
    (fun t=>by simpa only [hcr,hjr] using short_blockMoment_read r hr 4 (Or.inr rfl) t) hendpoint
  rw [←hmr,←hsr,←htr,←hjr,hb,hY,shortRatio_read r hgeom,←hl] at hmain
  have hbound:=shortEnergy_read r hgeom hvar
  have hH : 0≤(r.H:ℝ):=by unfold H;push_cast;positivity
  have hEN : 0≤ shortEnergy ((shortFullPrimes r.W).filter (fun q=>q≤ r.U))
      (fullBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) ((r.b:ℝ)-2*r.Y) (shortBlockMoment r 2) (shortBlockMoment r 4)) := by
    apply shortEnergy_nonneg
    · intro q hq
      have hh:=(mem_filter.mp (mem_filter.mp hq).1).2.1
      omega
    · intro n
      exact fullBlockCost_nonneg shortBase_three hH (shortBlockMoment_nonneg r 2) n
  have hG : 0<(r.G:ℝ) := by
    rw [shortG_real]
    apply add_pos_of_pos_of_nonneg zero_lt_one
    apply sum_nonneg
    intro q hq
    have hq' : (11:ℝ)< q:=by exact_mod_cast (shortEligible_spec.mp (List.mem_toFinset.mp hq)).1
    push_cast
    exact div_nonneg zero_le_one (by linarith)
  have hfac : 0≤((r.base/r.G:ℚ):ℝ) := by push_cast;exact div_nonneg hBpos.le hG.le
  have hbb : 0≤(r.b:ℝ) := by unfold b;push_cast;positivity
  rw [←neg_div] at hE2
  norm_num only [Nat.cast_ofNat] at hE2
  have hmult :=mul_le_mul hE2 hbound hEN ((exp_pos _).le.trans hE2)
  have htot :=add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hmult (by positivity : 0≤3*(r.b:ℝ)/2)) (r.M:ℝ)) hfac) (1e-7:ℝ)
  have hm' : c.F₃≤(r.price:ℝ) := by
    refine hmain.trans ?_
    unfold price
    push_cast
    simp only [Rat.cast_div] at htot
    convert htot using 1 <;> ring
  exact hm'.trans (r.fee_read hr)

end
end Second.Frames











