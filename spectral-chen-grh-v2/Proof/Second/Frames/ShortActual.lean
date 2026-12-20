import Second.Frames.ShortGram
import Second.Frames.CompactNormalize
import Second.Rows.Reflection
import Second.Frames.MiddleExactNormalize
import Chen.Estimates.Early.ReciprocalHighFact
import SpectralChen.Reflection.GlobalOrderedMicroBand

/-! The exact ordered pair sum for the singleton column frame, before
its relaxation to the complete finite prime list. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1500000

def shortLocal (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)

def shortEnergy (P : Finset ℕ) (F : ℕ→ℝ) : ℝ :=
  F 1+3*(∑ p∈P,shortLocal p*F p)+∑ p∈P,∑ q∈P.erase p,shortLocal p*shortLocal q*F (p*q)

theorem shortLocal_nonneg {p : ℕ} (hp : 3≤ p) : 0≤ shortLocal p := by
  have h : (3:ℝ)≤ p:=by exact_mod_cast hp
  unfold shortLocal
  exact div_nonneg (by linarith) (by linarith)

theorem shortEnergy_nonneg {P : Finset ℕ} (hp : ∀ p∈P,3≤ p) {F : ℕ→ℝ} (hF : ∀ n,0≤ F n) : 0≤ shortEnergy P F := by
  unfold shortEnergy
  refine add_nonneg (add_nonneg (hF 1) (mul_nonneg (by norm_num) (sum_nonneg fun p hp'=> mul_nonneg (shortLocal_nonneg (hp p hp')) (hF p)))) ?_
  exact sum_nonneg fun p hp'=> sum_nonneg fun q hq=> mul_nonneg (mul_nonneg (shortLocal_nonneg (hp p hp')) (shortLocal_nonneg (hp q (mem_erase.mp hq).2))) (hF _)
theorem phiWeight_singleton {p : ℕ} (hp : p.Prime) (h3 : 3≤ p) : phiWeight {p}=shortLocal p := by
  unfold phiWeight labelWeight colH shortLocal level
  simp only [prod_singleton,Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_lt.le]
  have hh:(3:ℝ)≤ p:=by exact_mod_cast h3
  unfold localH
  rw [div_pow,sq_sqrt (by linarith : 0≤(p:ℝ)-2)]
  ring

theorem phiWeight_empty : phiWeight ∅=1 := by simp [phiWeight,labelWeight,colH,level]

theorem phiWeight_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3≤ p) (hq3 : 3≤ q) (hne : p≠q) :
    phiWeight ({p}∪{q})=shortLocal p*shortLocal q := by
  have hdis : Disjoint ({p}:Finset ℕ) {q}:=by simpa using hne
  rw [phiWeight_disjoint hdis (by simpa using hp) (by simpa using hq),phiWeight_singleton hp hp3,phiWeight_singleton hq hq3]

theorem shortEnergy_mono {P R : Finset ℕ} (hsub : P⊆R) (hp : ∀ p∈R,3≤ p) {F : ℕ→ℝ} (hF : ∀ n,0≤ F n) : shortEnergy P F≤ shortEnergy R F := by
  unfold shortEnergy
  apply add_le_add
  · have h :=sum_le_sum_of_subset_of_nonneg (f:=fun p=> shortLocal p*F p) hsub (fun p h _=> mul_nonneg (shortLocal_nonneg (hp p h)) (hF p))
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤3)) (F 1)
  · have hinner (p : ℕ) (hp' : p∈P) : (∑ q∈P.erase p,shortLocal p*shortLocal q*F (p*q)) ≤
        ∑ q∈R.erase p,shortLocal p*shortLocal q*F (p*q) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hsub) (fun q hq _=>mul_nonneg (mul_nonneg (shortLocal_nonneg (hp p (hsub hp'))) (shortLocal_nonneg (hp q (mem_erase.mp hq).2))) (hF _))
    have hb (p : ℕ) (hp' : p∈R) : 0≤∑ q∈R.erase p,shortLocal p*shortLocal q*F (p*q) :=
      sum_nonneg fun q hq=>mul_nonneg (mul_nonneg (shortLocal_nonneg (hp p hp')) (shortLocal_nonneg (hp q (mem_erase.mp hq).2))) (hF _)
    exact (sum_le_sum hinner).trans (sum_le_sum_of_subset_of_nonneg (f:=fun p=>∑ q∈R.erase p,shortLocal p*shortLocal q*F (p*q)) hsub (fun p hp' _=>hb p hp'))

theorem short_pair_sum {N U : ℕ} (hU : 1≤ U) (h221 : U<221) (F : ℕ→ℝ) :
    (∑ d∈labels 1155 N U,∑ e∈labels 1155 N U,phiWeight (d∪e)*F (level (d∪e)))=shortEnergy (eligible 1155 N U) F := by
  let P:=eligible 1155 N U
  let J:=labels 1155 N U
  let qset (p : ℕ):Finset ℕ:={p}
  have hJ : J=insert ∅ (P.image qset) :=short_labels_singleton hU h221
  have hnone : (∅:Finset ℕ)∉P.image qset := by
    intro h
    obtain ⟨p,_,hp⟩:=mem_image.mp h
    have hh:p∈qset p:=mem_singleton_self p
    rw [hp] at hh
    simpa using hh
  have hinj : Function.Injective qset := fun _ _ h=> singleton_inj.mp h
  have hpr (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2.1
  have h3 (p : ℕ) (hp : p∈P) : 3≤ p := (mem_filter.mp hp).2.2.1
  have hE (d : Finset ℕ) : (∑ e∈J,phiWeight (d∪e)*F (level (d∪e)))=
      phiWeight d*F (level d)+∑ p∈P,phiWeight (d∪qset p)*F (level (d∪qset p)) := by
    rw [hJ,sum_insert hnone,union_empty,sum_image hinj.injOn]
  change (∑ d∈J,∑ e∈J,phiWeight (d∪e)*F (level (d∪e)))=shortEnergy P F
  have houter : (∑ d∈J,∑ e∈J,phiWeight (d∪e)*F (level (d∪e)))=
      (∑ e∈J,phiWeight (∅∪e)*F (level (∅∪e)))+∑ p∈P,∑ e∈J,phiWeight (qset p∪e)*F (level (qset p∪e)) := by
    calc
      _ = ∑ d∈insert ∅ (P.image qset),∑ e∈J,phiWeight (d∪e)*F (level (d∪e)) := by exact congrArg (fun S : Finset (Finset ℕ)=>∑ d∈S,∑ e∈J,phiWeight (d∪e)*F (level (d∪e))) hJ
      _ = _ := by rw [sum_insert hnone,sum_image hinj.injOn]
  rw [houter,hE ∅]
  have h0 : level ∅=1 := by simp [level]
  simp only [empty_union,phiWeight_empty,h0,one_mul]
  have he (p : ℕ) (hp : p∈P) : phiWeight (qset p)*F (level (qset p))=shortLocal p*F p := by
    unfold qset
    rw [phiWeight_singleton (hpr p hp) (h3 p hp)]
    simp [level]
  change _=shortEnergy P F
  rw [sum_congr rfl he]
  have hinner (p : ℕ) (hp : p∈P) : (∑ e∈J,phiWeight (qset p∪e)*F (level (qset p∪e)))=
      2*(shortLocal p*F p)+∑ q∈P.erase p,shortLocal p*shortLocal q*F (p*q) := by
    rw [hE,he p hp,←add_sum_erase _ _ hp]
    rw [union_self,he p hp]
    have htail : (∑ q∈P.erase p,phiWeight (qset p∪qset q)*F (level (qset p∪qset q)))=
        ∑ q∈P.erase p,shortLocal p*shortLocal q*F (p*q) := by
      apply sum_congr rfl
      intro q hq
      have hq' :=mem_erase.mp hq
      unfold qset
      rw [phiWeight_two (hpr p hp) (hpr q hq'.2) (h3 p hp) (h3 q hq'.2) hq'.1.symm]
      have hdis : Disjoint ({p}:Finset ℕ) {q}:=by simpa using hq'.1.symm
      rw [disjoint_level hdis]
      simp [level]
    rw [htail]
    ring
  rw [sum_congr rfl hinner]
  unfold shortEnergy
  rw [sum_add_distrib,←mul_sum]
  ring

end
end Second.Frames

/-! Normalize the complete singleton frame using the genuine low-prime
product. All missing prime divisors of N are charged only by the monotone
ratio over the full finite prime list. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def shortFullPrimes (W : ℕ) : Finset ℕ :=compactPrimes.filter (fun p=>11< p ∧ p≤ W)

theorem short_prime_small_base {p : ℕ} (hp : p.Prime) (h3 : 3≤ p) (h11 : p≤11) : p∈shortBase := by
  interval_cases p <;> first | decide | norm_num at hp

theorem shortBase_subset {z : ℝ} (hz : 11≤ z) : shortBase⊆primeSet z := by
  intro p hp
  have hpr:=shortBase_primes p hp
  have hp11 : p≤11 := by simp [shortBase] at hp;rcases hp with rfl|rfl|rfl|rfl <;> decide
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((by exact_mod_cast hp11 : (p:ℝ)≤11).trans hz))),hpr⟩

theorem shortFullPrimes_eq {z : ℝ} {W : ℕ} (hf : ⌊z⌋₊=W) (h221 : W<221) :
    shortFullPrimes W=(primeSet z).filter (fun p=>11< p) := by
  ext p
  unfold shortFullPrimes primeSet
  simp only [mem_filter,mem_range,hf]
  constructor
  · rintro ⟨hp,h11,hW⟩
    have hpr:=(compactOddSet_info p (by simp only [compactOddSet,mem_insert];exact Or.inr (Or.inr hp))).1
    exact ⟨⟨Nat.lt_succ_of_le hW,hpr⟩,h11⟩
  · rintro ⟨⟨hpW,hpr⟩,hp11⟩
    exact ⟨compact_coverage (by omega) (by omega) hpr,hp11,by omega⟩

theorem shortAlpha_reindex (N : ℕ) {z : ℝ} (hz : 11≤ z) :
    baseAlpha shortBase N=∏ p∈primeSet z,(if p∈shortBase ∧ ¬p∣N then vlocal p else 1) := by
  unfold baseAlpha
  have he : (primeSet z).filter (fun p=> p∈shortBase)=shortBase := by
    ext p; simp only [mem_filter];exact ⟨And.right,fun hp=>⟨shortBase_subset hz hp,hp⟩⟩
  conv_lhs => rw [←he,prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∈shortBase
  · have hp':=shortBase_primes p h
    have hu : IsUnit (N : ZMod p)↔¬p∣N := by rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp'.coprime_iff_not_dvd]
    unfold maskAlpha vlocal
    simp [h,hu]
  · simp [h]

theorem short_V_reindex (N : ℕ) {z : ℝ} (hz : 11≤ z) :
    V N z=baseAlpha shortBase N * removedProduct ((primeSet z).filter (fun p=>11< p ∧ ¬p∣N)) := by
  rw [V_reindex,shortAlpha_reindex N hz]
  unfold removedProduct
  rw [prod_filter,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpr:=(mem_filter.mp hp).2
  by_cases h:p∈shortBase
  · have h3 :=shortBase_three p h
    have h11 : p≤11 := by simp [shortBase] at h;rcases h with rfl|rfl|rfl|rfl <;> decide
    simp [h,h3,not_lt_of_ge h11]
  · by_cases h3:3≤ p
    · have h11 : 11< p := by by_contra! hh;exact h (short_prime_small_base hpr h3 hh)
      simp [h,h3,h11]
    · have h11 : ¬11< p := by omega
      simp [h,h3,h11]

theorem short_eligible_eq {N U W : ℕ} (hUW : U≤ W) (hz : 11≤(W:ℝ)) (h221 : W<221) :
    eligible 1155 N U=((shortFullPrimes W).filter (fun p=>¬p∣N)).filter (fun p=> p≤ U) := by
  have hK : (1155:ℕ).primeFactors=shortBase := by rw [←shortBase_level]; exact Nat.primeFactors_prod shortBase_primes
  ext p
  constructor
  · intro hp
    obtain ⟨hU,hpr,h3,hnd⟩:=mem_filter.mp hp
    have h13 :=eligible_short_ge hp
    have hW : p≤ W := (Nat.le_of_lt_succ (mem_range.mp hU)).trans hUW
    have hn : ¬p∣N := fun hd=> hnd (dvd_mul_of_dvd_right hd _)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨compact_coverage (by omega) (by omega) hpr,by omega,hW⟩,hn⟩,by exact Nat.le_of_lt_succ (mem_range.mp hU)⟩
  · intro hp
    obtain ⟨hp',hU⟩:=mem_filter.mp hp
    obtain ⟨hp'',hn⟩:=mem_filter.mp hp'
    obtain ⟨hm,h11,hW⟩:=mem_filter.mp hp''
    have hpr:=(compactOddSet_info p (by simp only [compactOddSet,mem_insert];exact Or.inr (Or.inr hm))).1
    have hnd : ¬p∣1155 := by
      intro h
      have hmem : p∈(1155:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,h,by decide⟩
      rw [hK] at hmem
      simp only [shortBase,mem_insert,mem_singleton] at hmem
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hU),hpr,by omega,fun hd=>(hpr.dvd_mul.mp hd).elim hnd hn⟩

theorem shortRatio_alpha (N U W : ℕ) {z : ℝ} (hU : 1≤ U) (hUW : U≤ W) (hz : 11≤ z)
    (h221 : W<221) (hf : ⌊z⌋₊=W) :
    baseAlpha shortBase N/(V N z*columnMass (labels 1155 N U) colH)≤ shortRatio U (shortFullPrimes W) := by
  let R:=shortFullPrimes W
  let P:=R.filter (fun p=>¬p∣N)
  have h3 : ∀ p∈R,3≤ p :=fun p hp=> by have h:=(mem_filter.mp hp).2.1;omega
  have hP:∀ p∈P,3≤ p:=fun p hp=> h3 p (mem_filter.mp hp).1
  have hHz : (11:ℝ)≤ W := by rw [←hf];exact_mod_cast (Nat.le_floor hz : 11≤⌊z⌋₊)
  have hG:=short_colMass (N:=N) hU (hUW.trans_lt h221)
  rw [short_eligible_eq hUW hHz h221] at hG
  have hα : 0< baseAlpha shortBase N := by
    unfold baseAlpha
    apply prod_pos
    intro p hp
    have hh : (3:ℝ)≤ p := by exact_mod_cast shortBase_three p hp
    unfold maskAlpha
    split_ifs
    · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    · norm_num
  have hV :=short_V_reindex N hz
  have hset : ((primeSet z).filter fun p=>11< p ∧ ¬p∣N)=P := by
    unfold P R
    rw [shortFullPrimes_eq hf h221]
    ext p; simp only [mem_filter];tauto
  rw [hset] at hV
  have hrel : baseAlpha shortBase N/(V N z*columnMass (labels 1155 N U) colH)=shortRatio U P := by
    rw [hV,hG]
    have hpos:=removedProduct_pos (P:=P) hP
    have hGpos : 0< columnMass (labels 1155 N U) colH :=columnMass_pos _ _ hU
    rw [hG] at hGpos
    have hProd : (removedProduct P)⁻¹=∏ p∈P,(1+1/((p:ℝ)-2)) := by
      rw [removedProduct_inv hP]
      apply prod_congr rfl
      intro p hp
      have h:(3:ℝ)≤ p:=by exact_mod_cast hP p hp
      field_simp [show (p:ℝ)-2≠0 by linarith] <;> ring
    unfold shortRatio
    rw [←hProd]
    field_simp [hα.ne',hpos.ne',hGpos.ne']
    simpa [P,R] using (div_self hGpos.ne').symm
  exact hrel.le.trans (shortRatio_mono U (filter_subset _ _) h3)

end
end Second.Frames

/-! The actual qHH reflected row in the small singleton frame. The
endpoint of the reflected prime is the full low-prime cutoff, whereas
the positive column sum may use any chosen prefix. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Fourier
set_option maxHeartbeats 3000000

variable (c : Cell)

theorem short_prime_coprime_base {p : ℕ} (hpr : p.Prime) (hp : 11< p) : p.Coprime (level shortBase) := by
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have hqpr:=shortBase_primes q hq
  have hq11 : q≤11 := by simp [shortBase] at hq;rcases hq with rfl|rfl|rfl|rfl <;> decide
  exact hpr.coprime_iff_not_dvd.mpr fun h=> by have he:=(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp h;omega

theorem short_sample_units {N : ℕ} (hz : 11≤ c.z) (hlo : c.Z≤ c.lo) :
    ∀ i∈c.sample N,(prod i).Coprime (level shortBase) := by
  intro i hi
  obtain ⟨hq,hrs⟩:=mem_product.mp hi
  obtain ⟨hr,hs⟩:=mem_product.mp hrs
  obtain ⟨_,hqpr,hqgt,_⟩:=mem_filter.mp hq
  have hrpr:=(mem_filter.mp hr).2.1
  have hspr:=(mem_filter.mp hs).2.1
  have hq11 : 11< i.1 := by exact_mod_cast hz.trans_lt hqgt
  have hr11 : 11< i.2.1 := by exact_mod_cast (hz.trans (exp_le_exp.mpr hlo)).trans_lt (c.long_gt hr)
  have hs11 : 11< i.2.2 := by exact_mod_cast (hz.trans (exp_le_exp.mpr hlo)).trans_lt (c.long_gt hs)
  unfold prod
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  exact ⟨⟨short_prime_coprime_base hqpr hq11,short_prime_coprime_base hrpr hr11⟩,short_prime_coprime_base hspr hs11⟩

theorem short_long_units {N U : ℕ} (hz : 11≤ c.z) (hlo : c.Z≤ c.lo) (hU : (U:ℝ)≤ c.z)
    {d e : Finset ℕ} (hd : d∈labels 1155 N U) (he : e∈labels 1155 N U) :
    ∀ r∈c.long,r.Coprime (level shortBase*level (d∪e)) := by
  intro r hr
  have hpr:=(mem_filter.mp hr).2.1
  have hr11 : 11< r := by exact_mod_cast (hz.trans (exp_le_exp.mpr hlo)).trans_lt (c.long_gt hr)
  have hrU : U< r := by exact_mod_cast (hU.trans (exp_le_exp.mpr hlo)).trans_lt (c.long_gt hr)
  rw [Nat.coprime_mul_iff_right]
  refine ⟨short_prime_coprime_base hpr hr11,?_⟩
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have hp' : p.Prime ∧ p≤ U := by
    rcases mem_union.mp hp with hp|hp
    · exact ⟨(prime_mem_label hd hp).1,(prime_mem_label hd hp).2.2.2⟩
    · exact ⟨(prime_mem_label he hp).1,(prime_mem_label he hp).2.2.2⟩
  exact hpr.coprime_iff_not_dvd.mpr fun h=> by have he:=(Nat.prime_dvd_prime_iff_eq hpr hp'.1).mp h;omega

theorem short_actual_reflection {N U W : ℕ} (hN : 0< N) (hU : 1≤ U) (hUW : U≤ W) (h221 : W<221)
    (hz : 11≤ c.z) (hW : ⌊c.z⌋₊=W) (hlo : c.Z≤ c.lo) {a M B J σ β : ℝ} (ha : a≤ log N)
    (hM : 0< M) (hB : 0≤ B) (hJ : 0≤ J) (hσ : 0≤σ) (hβ : 0≤β)
    (R₂ R₄ : Finset shortBase→ℝ) (h₂ : ∀ t,0≤ R₂ t) (h₄ : ∀ t,0≤ R₄ t)
    (hm2 : ∀ t : Finset shortBase,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^2)≤((level (blockPrimes t)).totient:ℝ)*(R₂ t)^2)
    (hm4 : ∀ t : Finset shortBase,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^4)≤((level (blockPrimes t)).totient:ℝ)*(R₄ t)^2)
    (hT : ∀ m,c.T5 m J B) (hprincipal : c.L N (fun _=>1)≤(N:ℝ)/6*M)
    (hmass : mass (c.short N)≤σ) (hspace : spacing (c.short N) c.Q≤β*exp (c.b-2*c.Y)) :
    c.L N (reflectedPrime N W)/(((N:ℝ)/6)*V N c.z)≤
      shortRatio U (shortFullPrimes W)*(M+3*c.b/2*exp (-a/2)*shortEnergy ((shortFullPrimes W).filter (fun p=> p≤ U))
        (fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄)) := by
  let F:=fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄
  let E:=shortEnergy ((shortFullPrimes W).filter (fun p=> p≤ U)) F
  let D:=3*c.b/2*exp (-a/2)*E
  let A (d e : Finset ℕ):=singleWeight d e*(3*c.b/2)*exp (-a/2)*((level (d∪e)).totient:ℝ)*F (level (d∪e))
  have hb:=c.bpos
  have hF : ∀ l,0≤ F l :=fullBlockCost_nonneg shortBase_three hJ h₂
  have hα : 0< baseAlpha shortBase N := by
    unfold baseAlpha
    apply prod_pos
    intro p hp
    have hh : (3:ℝ)≤ p := by exact_mod_cast shortBase_three p hp
    unfold maskAlpha
    split_ifs
    · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    · norm_num
  have hUz : (U:ℝ)≤ c.z := by rw [←hW] at hUW;exact (by exact_mod_cast hUW : (U:ℝ)≤⌊c.z⌋₊).trans (Nat.floor_le (by linarith))
  have hcap : ∀ p,p.Prime→p∣1155→p≤ W := by
    intro p hp hd
    have hmem : p∈(1155:ℕ).primeFactors :=Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
    rw [show (1155:ℕ).primeFactors=shortBase by rw [←shortBase_level]; exact Nat.primeFactors_prod shortBase_primes] at hmem
    have hp11 : p≤11 := by simp [shortBase] at hmem;rcases hmem with rfl|rfl|rfl|rfl <;> decide
    have hW11 : 11≤ W := by rw [←hW]; exact Nat.le_floor hz
    omega
  have hA : ∀ d e,d∈labels 1155 N U→e∈labels 1155 N U→0≤ A d e := by
    intro d e hd he
    have hS : 0≤ singleWeight d e:=by unfold singleWeight colH;exact prod_nonneg fun _ _=> by unfold localH;positivity
    unfold A
    have hf :=hF (level (d∪e))
    positivity
  have hSym : ∀ d e,A d e=A e d := by intro d e;unfold A singleWeight;rw [union_comm d e,inter_comm d e]
  have hP : ∀ d∈labels 1155 N U,principalOrdered c N d≤ M := by
    intro d hd
    apply principalOrdered_le
    exact (div_le_iff₀ (by positivity : 0<(N:ℝ)/6)).mpr (by simpa [mul_comm] using hprincipal)
  have herr (d e : Finset ℕ) (hd : d∈labels 1155 N U) (he : e∈labels 1155 N U) :
      |gram (c.sample N) (maskedWeight c N 1155 (baseAlpha shortBase N)) (fun d i=> column N d (prod i)) d e-
        (if d=e then principalOrdered c N d else 0)|≤ A d e := by
    have hd': d∈labels (level shortBase) N U:=by rwa [shortBase_level]
    have he': e∈labels (level shortBase) N U:=by rwa [shortBase_level]
    have h:=full_joint_bound c hN shortBase_primes shortBase_three hd' he' (by linarith) ha hB hJ hσ hβ R₂ R₄ h₂ h₄ hm2 hm4
      (short_sample_units c hz hlo) (short_long_units c hz hlo hUz hd he) hT hmass hspace
    simpa only [jointGram,shortBase_level,A,F] using h
  have hG : 1≤ columnMass (labels 1155 N U) colH := by
    rw [short_colMass hU (hUW.trans_lt h221)]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro p hp
    have hp':(3:ℝ)≤ p := by exact_mod_cast (mem_filter.mp hp).2.2.1
    exact div_nonneg zero_le_one (by linarith)
  have hW11 : (11:ℝ)≤ W := by rw [←hW];exact_mod_cast (Nat.le_floor hz : 11≤⌊c.z⌋₊)
  have hsub : eligible 1155 N U⊆(shortFullPrimes W).filter (fun p=> p≤ U) := by
    rw [short_eligible_eq hUW hW11 h221]
    exact filter_subset_filter _ (filter_subset _ _)
  have h3p : ∀ p∈(shortFullPrimes W).filter (fun p=> p≤ U),3≤ p :=by intro p hp;have h:=(mem_filter.mp (mem_filter.mp hp).1).2.1;omega
  have herrsum :=shortEnergy_mono hsub h3p hF
  have hmean : meanPrice (labels 1155 N U) colH (rowPrice (labels 1155 N U) A colH)≤ D := by
    unfold A
    have heq (d e : Finset ℕ) : singleWeight d e*(3*c.b/2)*exp (-a/2)*((level (d∪e)).totient:ℝ)*F (level (d∪e))=
      singleWeight d e*(3*c.b/2*exp (-a/2)*((level (d∪e)).totient:ℝ)*F (level (d∪e))) := by ring
    simp_rw [heq]
    rw [meanPrice_radical (K:=1155) (N:=N) (U:=U) (fun g=>3*c.b/2*exp (-a/2)*((level g).totient:ℝ)*F (level g))]
    have heq' : (∑ d∈labels 1155 N U,∑ e∈labels 1155 N U,labelWeight (d∪e)*(3*c.b/2*exp (-a/2)*((level (d∪e)).totient:ℝ)*F (level (d∪e))))=
      3*c.b/2*exp (-a/2)*(∑ d∈labels 1155 N U,∑ e∈labels 1155 N U,phiWeight (d∪e)*F (level (d∪e))) := by
      simp only [mul_sum]
      apply sum_congr rfl;intro d hd
      apply sum_congr rfl;intro e he
      unfold phiWeight;ring
    rw [heq',short_pair_sum hU (hUW.trans_lt h221)]
    have hE : 0≤ shortEnergy (eligible 1155 N U) F :=shortEnergy_nonneg (fun p hp=>(mem_filter.mp hp).2.2.1) hF
    have hfactor : 0≤3*c.b/2*exp (-a/2) := by positivity
    exact (div_le_self (mul_nonneg hfactor hE) hG).trans (mul_le_mul_of_nonneg_left herrsum hfactor)
  have hm :=ordered_physical_no_loss c hN hU hUW hcap hUz (hUz.trans (exp_le_exp.mpr hlo)) hα hM A (principalOrdered c N) hA hSym hP herr hmean
  have hratio :=shortRatio_alpha N U W hU hUW hz h221 hW
  refine hm.trans (mul_le_mul_of_nonneg_right hratio ?_)
  have hE : 0≤ E :=shortEnergy_nonneg h3p hF
  have hD : 0≤ D := by unfold D;positivity
  exact add_nonneg hM.le hD

end
end Second.Frames

/-! The independently certified small-window source is read on the same
physical row as the complete singleton frame. The prime endpoint retains
its own charged interval. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def shortBaseProd (W : ℕ) : ℝ := ∏ p∈shortFullPrimes W,shortLocal p

theorem short_V_one {z : ℝ} {W : ℕ} (hz : 11≤ z) (hW : ⌊z⌋₊=W) (h221 : W<221) :
    V 1 z=(9/32)/shortBaseProd W := by
  have hV :=short_V_reindex 1 hz
  have hset : ((primeSet z).filter fun p=>11< p ∧ ¬p∣1)=shortFullPrimes W := by
    rw [shortFullPrimes_eq hW h221]
    ext p
    simp only [mem_filter]
    constructor
    · exact fun h=>⟨h.1,h.2.1⟩
    · intro h
      exact ⟨h.1,h.2,(mem_filter.mp h.1).2.not_dvd_one⟩
  rw [hset] at hV
  have hα : baseAlpha shortBase 1=(9/32:ℝ) := by
    norm_num [baseAlpha,maskAlpha,shortBase,prod_insert]
  have hp : ∀ p∈shortFullPrimes W,3≤ p := by intro p hp;have h:=(mem_filter.mp hp).2.1;omega
  have hprod :=removedProduct_inv hp
  change (removedProduct (shortFullPrimes W))⁻¹=shortBaseProd W at hprod
  rw [hα] at hV
  rw [hV,←hprod,div_inv_eq_mul]

theorem short_endpoint_bound {N W : ℕ} (hN : 0< N) (c : Second.Rows.Cell N) {a b v ε : ℝ}
    (ha : a≤ log N) (hb : c.b=b) (hV : v≤ V N (exp c.Z)) (hv : 0< v)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z)) (he : 6*b*W*exp (-a)/v≤ε) :
    c.b*(W:ℝ)/c.Bstar≤ε := by
  have hV0:=hv.trans_le hV
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hN' :=(le_log_iff_exp_le hn).mp ha
  have hrecip : 1/(N:ℝ)≤ exp (-a) := by rw [exp_neg,←one_div];exact div_le_div_of_nonneg_left zero_le_one (exp_pos _) hN'
  rw [hB,hb]
  calc
    _ = 6*b*W*(1/(N:ℝ))/V N (exp c.Z) := by field_simp [hn.ne',hV0.ne'] <;> ring
    _ ≤ 6*b*W*exp (-a)/v := by
      have hb0 : 0≤ b:=by rw [←hb];have h:=c.log_le_b;exact (log_natCast_nonneg _).trans h
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrecip (by positivity)) hv hV
    _ ≤ _ := he

theorem short_source_reflected {N U W : ℕ} (G : GRH) (hN : 0< N) {p : Lower.Row} (hp : p∈Micro.current)
    (c : Second.Rows.Cell N) (ha : (p.lo:ℝ)/400≤ log N) (hb : log N≤(p.hi:ℝ)/400)
    (hZ : c.Z=(p.iz:ℝ)/16) (hY : c.Y=(p.iy:ℝ)/16) (hb' : c.b=(p.hi:ℝ)/400)
    (hB : c.Bstar=((N:ℝ)/6)*V N (exp c.Z))
    (hb0 : 25/12< c.b) (hU : 1≤ U) (hUW : U≤ W) (h221 : W<221) (hz : 11≤ exp c.Z) (hW : ⌊exp c.Z⌋₊=W) (hlo : c.Z≤ c.Y-1/16)
    (hM : 0<(SignedReflection.Reciprocal.Micro.highM p:ℝ)/2^52)
    (R₂ R₄ : Finset shortBase→ℝ) (h₂ : ∀ t,0≤ R₂ t) (h₄ : ∀ t,0≤ R₄ t)
    (hm2 : ∀ t : Finset shortBase,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log (ψ.conductor:ℝ))^2)≤((level (blockPrimes t)).totient:ℝ)*(R₂ t)^2)
    (hm4 : ∀ t : Finset shortBase,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((p.deficit:ℝ)/10^9+(p.t:ℝ)/10^9*log (ψ.conductor:ℝ))^4)≤((level (blockPrimes t)).totient:ℝ)*(R₄ t)^2)
    (hε : 6*c.b*W*exp (-(p.lo:ℝ)/400)/((9/32)/shortBaseProd W)≤1e-7) :
    c.F₃≤1e-7+shortRatio U (shortFullPrimes W)*((SignedReflection.Reciprocal.Micro.highM p:ℝ)/2^52+
      3*c.b/2*exp (-(p.lo:ℝ)/800)*shortEnergy ((shortFullPrimes W).filter (fun q=> q≤ U))
      (fullBlockCost ((p.t:ℝ)/10^9) ((p.s:ℝ)/10^9) ((p.o:ℝ)/10^9) (c.b-2*c.Y) R₂ R₄)) := by
  let d : Cell := ⟨c.Z,c.Y,c.b,1/16,by norm_num,hb0,c.Z_le_M.trans c.M_le_Y⟩
  have hfit : Micro.Matches d p :=⟨rfl,hb',hY,hZ⟩
  have hprincipal:=SignedReflection.Reciprocal.Micro.high_cost G hp hfit N hN ha hb
  have hT:=Micro.T5' G hp hfit
  have hT9:=Micro.T9 G hp hfit N
  have hmain:=short_actual_reflection d (N:=N) (U:=U) (W:=W) hN hU hUW h221 hz hW hlo ha hM (by positivity) (by positivity) (by positivity) (by positivity)
    R₂ R₄ h₂ h₄ hm2 hm4 hT hprincipal hT9.1 hT9.2
  have hV1 :=short_V_one hz hW h221
  have hVpos : 0<(9/32)/shortBaseProd W := by rw [←hV1];exact V_pos 1 _
  have hV :=ExactMiddleRow.V_one_le N (exp c.Z)
  rw [hV1] at hV
  have he :=short_endpoint_bound (N:=N) (W:=W) (ε:=1e-7) hN c (a:=(p.lo:ℝ)/400) (b:=c.b) ha rfl hV hVpos hB (by simpa [neg_div] using hε)
  have hF:=Second.Rows.Reflection.F₃_frame c d rfl rfl rfl W
  rw [add_div,hB] at hF
  change c.F₃≤ c.b*(W:ℝ)/(((N:ℝ)/6)*V N (exp c.Z))+d.L N (reflectedPrime N W)/(((N:ℝ)/6)*V N (exp c.Z)) at hF
  rw [←hB] at hF
  rw [show d.z=exp c.Z by rfl,←hB] at hmain
  have hf :=hF.trans (add_le_add he hmain)
  simpa [d,show -((p.lo:ℝ)/400)/2=-(p.lo:ℝ)/800 by ring] using hf

end
end Second.Frames




