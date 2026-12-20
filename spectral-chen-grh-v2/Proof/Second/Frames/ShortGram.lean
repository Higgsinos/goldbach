import Second.Frames.OrderedPhysicalDiagonal
import Second.Frames.BaseMoments15
import Second.Frames.MiddleDelta
import Second.Frames.MiddleNormalize

/-! For the smaller windows the cutoff lies below every actual prime
factor of a sampled row. The complete Bessel frame has no lost columns. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows

variable (c : Cell)

theorem reflected_mass_units {N K U : ℕ} (hN : 0< N) (hcap : ∀ p,p.Prime→p∣K→p≤ U) {α : ℝ} (hα : 0<α) :
    c.L N (reflectedPrime N U)=(α*((N:ℝ)/6))*trueMass (trueRows c N U) (maskedWeight c N K α) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  unfold trueMass
  rw [mul_sum]
  have he (i : Triple) (hi : i∈trueRows c N U) : α*((N:ℝ)/6)*maskedWeight c N K α i=c.density N i := by
    obtain ⟨hp,hU⟩:=(mem_filter.mp hi).2
    have hcop : (N-prod i).Coprime K := hp.coprime_iff_not_dvd.mpr (fun hd=>(not_le_of_gt hU) (hcap _ hp hd))
    rw [maskedWeight,ite_eq_left hcop]
    field_simp [hα.ne',hn.ne']
  rw [sum_congr rfl he]
  unfold trueRows
  rw [sum_filter]
  unfold L reflectedPrime
  exact sum_congr rfl fun i hi=> by split_ifs <;> ring

theorem short_no_lost {N K U : ℕ} (hU : (U:ℝ)≤ c.z) (hU' : (U:ℝ)≤ exp c.lo) (i : Triple) (hi : i∈c.sample N) :
    (labels K N U).filter (fun d=> lost d (prod i))=∅ := by
  obtain ⟨hq,hrs⟩:=mem_product.mp hi
  obtain ⟨hr,hs⟩:=mem_product.mp hrs
  obtain ⟨_,hqpr,hqgt,_⟩:=mem_filter.mp hq
  have hrpr :=(mem_filter.mp hr).2.1
  have hspr :=(mem_filter.mp hs).2.1
  have hUr : U< i.2.1 := by exact_mod_cast hU'.trans_lt (c.long_gt hr)
  have hUs : U< i.2.2 := by exact_mod_cast hU'.trans_lt (c.long_gt hs)
  have hUq : U< i.1 := by exact_mod_cast hU.trans_lt hqgt
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hd',hloss⟩:=mem_filter.mp hd
  change lost d (i.1*i.2.1*i.2.2) at hloss
  rw [one_short_loss hqpr hrpr hspr hUr hUs hd'] at hloss
  exact (not_le_of_gt hUq) (prime_mem_label hd' hloss).2.2.2

theorem ordered_physical_no_loss {N K U W0 : ℕ} (hN : 0< N) (hU : 1≤ U)
    (hUW : U≤ W0) (hcap : ∀ p,p.Prime→p∣K→p≤ W0) (hUz : (U:ℝ)≤ c.z) (hUl : (U:ℝ)≤ exp c.lo)
    {α M D : ℝ} (hα : 0<α) (hM : 0< M)
    (A : Finset ℕ→Finset ℕ→ℝ) (P : Finset ℕ→ℝ)
    (hA : ∀ d e,d∈labels K N U→e∈labels K N U→0≤ A d e)
    (hAs : ∀ d e,A d e=A e d) (hP : ∀ d∈labels K N U,P d≤ M)
    (herr : ∀ d e,d∈labels K N U→e∈labels K N U→
      |gram (c.sample N) (maskedWeight c N K α) (fun d i=> column N d (prod i)) d e-(if d=e then P d else 0)|≤ A d e)
    (hmean : meanPrice (labels K N U) colH (rowPrice (labels K N U) A colH)≤ D) :
    c.L N (reflectedPrime N W0)/(((N:ℝ)/6)*V N c.z)≤(α/(V N c.z*columnMass (labels K N U) colH))*(M+D) := by
  let J:=labels K N U
  let R:=c.sample N
  let S:=trueRows c N W0
  let W:=maskedWeight c N K α
  let E:=rowPrice J A colH
  let m:=meanPrice J colH E
  let G:=columnMass J colH
  have hG : 0< G :=columnMass_pos K N hU
  have hs : S⊆R:=filter_subset _ _
  have hw : ∀ i∈R,0≤ W i := fun i _=> maskedWeight_nonneg c N K α hα i
  have ht : ∀ i∈S,(N-prod i).Prime ∧ U< N-prod i := fun i hi=>⟨(mem_filter.mp hi).2.1,hUW.trans_lt (mem_filter.mp hi).2.2⟩
  have hE : ∀ d∈J,0≤ E d :=fun d hd=> rowPrice_nonneg J A colH hA (fun d hd=> colH_pos hd) hd
  have hrow : ∀ i∈S,(∑ d∈J.filter (fun d=> lost d (prod i)),(colH d)^2)≤ G*0 := by
    intro i hi
    exact le_of_eq (by rw [short_no_lost c hUz hUl i (hs hi),sum_empty,mul_zero])
  have hgram :=diagonal_gram R J W (fun d i=> column N d (prod i)) A colH P M hA hAs
    (fun d hd=> colH_pos hd) hP herr
  have hm :=physical_diagonal_bound R S W prod N K U hs hw ht E M 0 hM hE hU hrow (by norm_num) hgram
  simp only [mul_zero,zero_mul,sub_zero,mul_one] at hm
  rw [reflected_mass_units c hN hcap hα]
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  change (α*((N:ℝ)/6)*trueMass S W)/(((N:ℝ)/6)*V N c.z)≤_
  rw [show (α*((N:ℝ)/6)*trueMass S W)/(((N:ℝ)/6)*V N c.z)=α/V N c.z*trueMass S W by
    field_simp [hn.ne',(V_pos N c.z).ne']]
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg hα.le (V_pos N c.z).le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add_right hmean M) hG.le) (div_nonneg hα.le (V_pos N c.z).le)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Second.Frames

/-! The exact active-character support distribution on any finite prime
base. A nonprincipal local coordinate has p-2 choices. This supplies the
eight conductor blocks of the four-prime base without coarsening the
actual conductor of any character. -/
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {s : Finset ℕ}

def activeSupport (ψ : LocalFamily s) : Finset s := univ.filter fun p=>ψ p≠1
abbrev ActiveFamily (t : Finset s) := ∀ p : t,{χ : DirichletCharacter ℂ p.val.val // χ≠1}

def extendActive (t : Finset s) (χ : ActiveFamily t) : LocalFamily s :=
  extendBlock t fun p=>(χ p).val

theorem extendActive_support (t : Finset s) (χ : ActiveFamily t) : activeSupport (extendActive t χ)=t := by
  ext p
  simp only [activeSupport,mem_filter,mem_univ,true_and,extendActive,extendBlock]
  by_cases hp:p∈t
  · simp [hp,(χ ⟨p,hp⟩).property]
  · simp [hp]

theorem extendActive_injective (t : Finset s) : Function.Injective (extendActive t) := by
  intro χ η h
  have hh :=extendBlock_injective t h
  funext p
  exact Subtype.ext (congrFun hh p)

theorem active_image (t : Finset s) :
    (univ : Finset (ActiveFamily t)).image (extendActive t)=univ.filter (fun ψ=> activeSupport ψ=t) := by
  ext ψ
  simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨χ,rfl⟩;exact extendActive_support t χ
  · intro h
    let χ : ActiveFamily t:=fun p=>⟨ψ p.val,(mem_filter.mp (h.symm ▸ p.property : p.val∈activeSupport ψ)).2⟩
    refine ⟨χ,?_⟩
    funext p
    by_cases hp:p∈t
    · simp [extendActive,extendBlock,hp,χ]
    · have hψ : ψ p=1 := by
        by_contra! hnot
        have hmem:p∈activeSupport ψ:=mem_filter.mpr ⟨mem_univ _,hnot⟩
        exact hp (h ▸ hmem)
      simp [extendActive,extendBlock,hp,hψ]

def supportMultiplicity (t : Finset s) : ℕ := ∏ p∈t,(p.val-2)

theorem activeFamily_card (t : Finset s) (hp : ∀ p∈s,p.Prime) :
    Fintype.card (ActiveFamily t)=supportMultiplicity t := by
  unfold supportMultiplicity
  rw [Fintype.card_pi,←prod_coe_sort t (fun p : s=> p.val-2)]
  apply prod_congr rfl
  intro p hmem
  letI : NeZero p.val.val:=⟨(hp p.val.val p.val.property).ne_zero⟩
  letI : DecidableEq (DirichletCharacter ℂ p.val.val) := Classical.decEq _
  have hcard : Fintype.card (DirichletCharacter ℂ p.val.val)=p.val.val.totient := by
    rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hprincipal : Fintype.card {χ : DirichletCharacter ℂ p.val.val // χ=1}=1 := by simp
  have h : Fintype.card {χ : DirichletCharacter ℂ p.val.val // χ≠1}=p.val.val.totient-1 := by
    rw [Fintype.card_subtype_compl,hprincipal,hcard]
  calc
    _ = p.val.val.totient-1 := by convert h using 1 <;> apply Subsingleton.elim
    _ = _ := by rw [Nat.totient_prime (hp p.val.val p.val.property)]; omega

theorem activeSupport_card (t : Finset s) (hp : ∀ p∈s,p.Prime) :
    (univ.filter (fun ψ : LocalFamily s=> activeSupport ψ=t)).card=supportMultiplicity t := by
  rw [←active_image,card_image_of_injective _ (extendActive_injective t),card_univ]
  exact activeFamily_card t hp

theorem activeConductor_support (ψ : LocalFamily s) :
    activeConductor s ψ=level (blockPrimes (activeSupport ψ)) := by
  unfold activeConductor activeSupport level blockPrimes
  rw [prod_image (fun a ha b hb h=> Subtype.ext h),prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases h : ψ p=1 <;> simp [h]

theorem baseMoment_support {B J : ℝ} (hB : 0≤ B) (hJ : 0≤ J) (hp : ∀ p∈s,p.Prime) (i : ℕ) :
    (∑ ψ : DirichletCharacter ℂ (level s),(B+J*log (ψ.conductor:ℝ))^i)≤
    ∑ t∈(univ : Finset s).powerset,(supportMultiplicity t:ℝ)*(B+J*log (level (blockPrimes t):ℝ))^i := by
  rw [←Equiv.sum_comp (completeCharacters hp)]
  calc
    _ ≤ ∑ ψ : LocalFamily s,(B+J*log (activeConductor s ψ:ℝ))^i := by
      apply sum_le_sum
      intro ψ hψ
      have h:=toCharacter_conductor_le hp ψ
      have hpos : 0<(toCharacter s ψ).conductor := Nat.pos_of_dvd_of_pos (toCharacter s ψ).conductor_dvd_level (level_pos hp)
      have hlog:=log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h : ((toCharacter s ψ).conductor:ℝ)≤ activeConductor s ψ)
      change (B+J*log ((toCharacter s ψ).conductor:ℝ))^i≤(B+J*log (activeConductor s ψ:ℝ))^i
      exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) B) i
    _ = _ := by
      rw [←sum_fiberwise_of_maps_to (t:=(univ : Finset s).powerset) (g:=activeSupport) (fun ψ hψ=> mem_powerset.mpr (subset_univ _))]
      apply sum_congr rfl
      intro t ht
      have he : (∑ ψ∈univ.filter (fun ψ=> activeSupport ψ=t),(B+J*log (activeConductor s ψ:ℝ))^i)=
          ∑ _ψ∈univ.filter (fun ψ : LocalFamily s=> activeSupport ψ=t),(B+J*log (level (blockPrimes t):ℝ))^i := by
        exact sum_congr rfl fun ψ hψ=> by rw [activeConductor_support,(mem_filter.mp hψ).2]
      rw [he,sum_const,nsmul_eq_mul,activeSupport_card _ hp]

end
end Second.Frames

/-! The complete unit-group Gram estimate with an arbitrary prime base.
The frequency block retains its own conductor moments and the actual
short Parseval cost. This is the unsplit positive price in the small
reflected cells. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def fullBlockCost {s : Finset ℕ} (J σ β w : ℝ) (R₂ R₄ : Finset s→ℝ) (l : ℕ) : ℝ :=
  ∑ t∈(univ : Finset s).powerset,blockWeight t*((level (blockPrimes t)).totient:ℝ)*
    √(σ+β*exp w/((level (blockPrimes t):ℝ)*l))*middleP J (R₂ t) (R₄ t) (log l)

theorem fullBlockCost_nonneg {s : Finset ℕ} (h3 : ∀ p∈s,3≤ p) {J σ β w : ℝ} (hJ : 0≤ J)
    {R₂ R₄ : Finset s→ℝ} (h₂ : ∀ t,0≤ R₂ t) (l : ℕ) : 0≤ fullBlockCost (s:=s) J σ β w R₂ R₄ l := by
  unfold fullBlockCost
  apply sum_nonneg
  intro t ht
  exact mul_nonneg (mul_nonneg (mul_nonneg (blockWeight_nonneg h3 t) (by positivity)) (sqrt_nonneg _))
    (middleP_nonneg hJ (h₂ t) (log_natCast_nonneg l))

variable (c : Cell)

theorem full_joint_bound {s d e : Finset ℕ} {N U : ℕ} (hN : 0< N) (hs : ∀ p∈s,p.Prime) (h3 : ∀ p∈s,3≤ p)
    (hd : d∈labels (level s) N U) (he : e∈labels (level s) N U) (hz : 2≤ c.z) {a B J σ β : ℝ}
    (ha : a≤ log N) (hB : 0≤ B) (hJ : 0≤ J) (hσ : 0≤σ) (hβ : 0≤β)
    (R₂ R₄ : Finset s→ℝ) (h₂ : ∀ t,0≤ R₂ t) (h₄ : ∀ t,0≤ R₄ t)
    (hm2 : ∀ t : Finset s,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^2)≤((level (blockPrimes t)).totient:ℝ)*(R₂ t)^2)
    (hm4 : ∀ t : Finset s,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^4)≤((level (blockPrimes t)).totient:ℝ)*(R₄ t)^2)
    (hunit : ∀ i∈c.sample N,(prod i).Coprime (level s))
    (hLong : ∀ r∈c.long,r.Coprime (level s*level (d∪e))) (hT : ∀ m,c.T5 m J B)
    (hmass : mass (c.short N)≤σ) (hspace : spacing (c.short N) c.Q≤β*exp (c.b-2*c.Y)) :
    |jointGram c N s d e-(if d=e then principalOrdered c N d else 0)|≤
      singleWeight d e*(3*c.b/2)*exp (-a/2)*((level (d∪e)).totient:ℝ)*fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄ (level (d∪e)) := by
  let l:=level (d∪e)
  have hl:=level_pos (union_primes hd he)
  letI : NeZero l:=⟨hl.ne'⟩
  have hα:0< baseAlpha s N:=by
    unfold baseAlpha
    apply prod_pos
    intro p hp
    have hh : (3:ℝ)≤ p:=by exact_mod_cast h3 p hp
    unfold maskAlpha
    split_ifs
    · apply sub_pos.mpr; exact (div_lt_one (by linarith)).mpr (by linarith)
    · norm_num
  have hmat:=joint_nonprincipal_weighted c N hN hs hd he hα hunit h3
  let F (ψ : LocalFamily s) := ∑ χ∈univ.filter (fun χ : Family d e=>ψ≠(fun _=>1)∨χ≠tensorPrincipal d e),‖jointMoment c N s d e ψ χ‖
  change _≤ singleWeight d e/((N:ℝ)/6)*(∑ ψ : LocalFamily s,majorBase s ψ*F ψ) at hmat
  rw [majorBase_complete_blocks] at hmat
  have hentry (t : Finset s) (ht : t∈(univ : Finset s).powerset) :
      blockWeight t*(∑ ψ : BlockFamily t,F (extendBlock t ψ))≤
      c.b/4*√(N:ℝ)*(l.totient:ℝ)*(blockWeight t*((level (blockPrimes t)).totient:ℝ)*
        √(σ+β*exp (c.b-2*c.Y)/((level (blockPrimes t):ℝ)*l))*middleP J (R₂ t) (R₄ t) (log l)) := by
    let k:=level (blockPrimes t)
    letI : NeZero k:=⟨(level_pos (fun p hp=> hs p (blockPrimes_subset t hp))).ne'⟩
    letI : NeZero (k*l):=⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have hkl : k.Coprime l :=block_level_coprime hd he
    have ho : Odd k := by
      have hodd : ∀ p∈blockPrimes t,Odd p := fun p hp=>(hs p (blockPrimes_subset t hp)).odd_of_ne_two (by have h:=h3 p (blockPrimes_subset t hp);omega)
      unfold k level
      apply Finset.prod_induction _ _root_.Odd
      · exact fun _ _ ha hb=> ha.mul hb
      · exact odd_one
      exact hodd
    have hlong : ∀ r∈c.long,r.Coprime (k*l) := fun r hr=>
      (hLong r hr).of_dvd_right (mul_dvd_mul (block_level_dvd t) (dvd_refl l))
    have h:=complete_group_price (k:=k) (l:=l) (N:=N) c hN hz hkl (ho.mul (union_level_odd hd he))
      hlong hJ hB (h₂ t) (h₄ t) (hT _) (hm2 t) (hm4 t)
    have hcost : c.cost N (k*l)≤√(σ+β*exp (c.b-2*c.Y)/((k:ℝ)*l)) := by
      unfold cost
      push_cast
      exact sqrt_le_sqrt (add_le_add hmass (div_le_div_of_nonneg_right hspace (by positivity)))
    have hp:=middleP_nonneg (R₄:=R₄ t) hJ (h₂ t) (log_natCast_nonneg l)
    dsimp [F]
    rw [complete_joint_block c hs hd he hunit]
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (show 0≤ c.b/4*((k*l).totient:ℝ) by have:=c.bpos;positivity))
      (mul_nonneg (sqrt_nonneg (N:ℝ)) hp)
    have h' :=h.trans (by simpa only [middleP] using hbound)
    refine (mul_le_mul_of_nonneg_left h' (blockWeight_nonneg h3 t)).trans_eq ?_
    rw [Nat.totient_mul hkl,Nat.cast_mul]
    simp only [k,middleP]
    ring
  have hsum:=sum_le_sum hentry
  simp only [←mul_sum] at hsum
  have hS : 0≤ singleWeight d e := by unfold singleWeight colH;exact prod_nonneg fun _ _=> by unfold localH;positivity
  have hN0 : (0:ℝ)< N := by exact_mod_cast hN
  have hroot : √(N:ℝ)/((N:ℝ)/6)≤6*exp (-a/2) := by
    have he : √(N:ℝ)=exp (log N/2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).1
      rw [sq_sqrt hN0.le,pow_two,←exp_add,show log (N:ℝ)/2+log N/2=log N by ring,exp_log hN0]
    have hp : -log (N:ℝ)/2≤ -a/2 := by linarith only [ha]
    have hh : √(N:ℝ)/((N:ℝ)/6)=6*exp (-log N/2) := by
      rw [neg_div,exp_neg,←he]
      field_simp [hN0.ne',show √(N:ℝ)≠0 by positivity]
      nlinarith only [sq_sqrt hN0.le]
    rw [hh]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hp) (by norm_num)
  refine hmat.trans ((mul_le_mul_of_nonneg_left hsum (div_nonneg hS (by positivity))).trans ?_)
  have hcost0 : 0≤ fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄ l :=fullBlockCost_nonneg h3 hJ h₂ l
  have hh:=mul_le_mul_of_nonneg_right hroot (show 0≤ singleWeight d e*(c.b/4)*(l.totient:ℝ)*fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄ l by have:=c.bpos;positivity)
  change singleWeight d e/((N:ℝ)/6)*(c.b/4*√(N:ℝ)*(l.totient:ℝ)*fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄ l)≤
    singleWeight d e*(3*c.b/2)*exp (-a/2)*(l.totient:ℝ)*fullBlockCost J σ β (c.b-2*c.Y) R₂ R₄ l
  convert hh using 1 <;> ring

end
end Second.Frames

/-! In a column cutoff below 13*17 every admissible nonempty radical is a
single prime. Division by the corresponding column mass preserves the
monotonicity of the product over active primes. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

set_option maxHeartbeats 1000000

def shortRatio (U : ℕ) (P : Finset ℕ) : ℝ :=
  (∏ p∈P,(1+1/((p:ℝ)-2)))/(1+∑ p∈P.filter (fun p=> p≤ U),1/((p:ℝ)-2))

theorem shortRatio_insert (U : ℕ) (P : Finset ℕ) {p : ℕ} (hp : p∉P) (h3 : 3≤ p) (hP : ∀ q∈P,3≤ q) :
    shortRatio U P≤ shortRatio U (insert p P) := by
  let w (q : ℕ):ℝ :=1/((q:ℝ)-2)
  let T:=P.filter (fun q=> q≤ U)
  let A:=∏ q∈P,(1+w q)
  let S:=1+∑ q∈T,w q
  have hwp : 0≤ w p := by
    unfold w
    have h : (3:ℝ)≤ p := by exact_mod_cast h3
    exact div_nonneg zero_le_one (by linarith)
  have hwq : ∀ q∈P,0≤ w q:=by
    intro q hq
    unfold w
    have h:(3:ℝ)≤ q:=by exact_mod_cast hP q hq
    exact div_nonneg zero_le_one (by linarith)
  have hA : 0≤ A:=prod_nonneg fun q hq=> add_nonneg zero_le_one (hwq q hq)
  have hS : 1≤ S := by unfold S;exact le_add_of_nonneg_right (sum_nonneg fun q hq=> hwq q (mem_filter.mp hq).1)
  have hS0:0< S:=by linarith
  unfold shortRatio
  rw [prod_insert hp]
  by_cases h : p≤ U
  · rw [filter_insert,if_pos h,sum_insert (by intro hh;exact hp (mem_filter.mp hh).1)]
    change A/S≤(1+w p)*A/(1+(w p+∑ q∈T,w q))
    rw [show 1+(w p+∑ q∈T,w q)=S+w p by unfold S; ring]
    rw [div_le_div_iff₀ hS0 (by linarith)]
    have h:=mul_nonneg hwp (show 0≤ S-1 by linarith)
    nlinarith only [mul_nonneg hA h]
  · rw [filter_insert,if_neg h]
    change A/S≤(1+w p)*A/S
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hA hwp]) hS0.le

theorem shortRatio_mono (U : ℕ) {P R : Finset ℕ} (hP : P⊆R) (h3 : ∀ p∈R,3≤ p) :
    shortRatio U P≤ shortRatio U R := by
  have aux (S : Finset ℕ) (hdis : Disjoint P S) (h3 : ∀ p∈P∪S,3≤ p) :
      shortRatio U P≤ shortRatio U (P∪S) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [union_insert] at h3 ⊢
      have hd : Disjoint P S:=hdis.mono_right (subset_insert _ _)
      have hq' : q∉P∪S := by
        simp only [mem_union,not_or]
        exact ⟨fun hp=> disjoint_left.mp hdis hp (mem_insert_self _ _),hq⟩
      have h3q : 3≤ q := h3 q (mem_insert_self _ _)
      have hP' : ∀ r∈P∪S,3≤ r := fun r hr=> h3 r (mem_insert_of_mem hr)
      exact (ih hd hP').trans (shortRatio_insert U (P∪S) hq' h3q hP')
  let S:=R\P
  have he : P∪S=R := union_sdiff_of_subset hP
  have hdis : Disjoint P S:=disjoint_left.mpr fun q hq hq' => (mem_sdiff.mp hq').2 hq
  rw [←he] at h3 ⊢
  exact aux S hdis h3

end
end Second.Frames

/-! Small column cutoff for the four-prime base. Distinct primes beyond
11 cannot produce a two-prime radical below 13*17. The exact singleton
mass and ordered pair sum are retained. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1000000

def shortBase : Finset ℕ := {3,5,7,11}
theorem shortBase_level : level shortBase=1155 := by norm_num [shortBase,level,prod_insert]
theorem shortBase_primes : ∀ p∈shortBase,p.Prime := by
  intro p hp
  simp only [shortBase,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide
theorem shortBase_three : ∀ p∈shortBase,3≤ p := by
  intro p hp
  simp only [shortBase,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

theorem eligible_short_ge {N U : ℕ} {p : ℕ} (hp : p∈eligible 1155 N U) : 13≤ p := by
  obtain ⟨_,hpr,h3,hnd⟩:=mem_filter.mp hp
  by_contra! h
  have he : p∣1155 := by interval_cases p <;> first | decide | norm_num at hpr
  exact hnd (dvd_mul_of_dvd_left he N)

theorem short_prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp13 : 13≤ p) (hq13 : 13≤ q) (hne : p≠q) : 221≤ p*q := by
  by_cases hpq : p≤ q
  · have hq17 : 17≤ q := by
      by_contra! hh
      interval_cases q <;> norm_num at hq <;> omega
    exact (show 221=13*17 by decide).le.trans (Nat.mul_le_mul hp13 hq17)
  · have hp17 : 17≤ p := by
      by_contra! hh
      interval_cases p <;> norm_num at hp <;> omega
    exact (show 221=17*13 by decide).le.trans (Nat.mul_le_mul hp17 hq13)

theorem short_labels_singleton {N U : ℕ} (hU : 1≤ U) (h221 : U<221) :
    labels 1155 N U=insert ∅ ((eligible 1155 N U).image (fun p=>({p}:Finset ℕ))) := by
  ext d
  constructor
  · intro hd
    have hall (p q : ℕ) (hp : p∈d) (hq : q∈d) : p=q := by
      by_contra! hne
      have hD : ({p,q}:Finset ℕ)⊆d := by intro x hx; rcases (by simpa using hx : x=p∨x=q) with rfl|rfl <;> assumption
      have hpr:=(prime_mem_label hd hp).1
      have hqr:=(prime_mem_label hd hq).1
      have hlev : p*q∣level d := by
        have h:=prod_dvd_prod_of_subset _ _ (fun x=> x) hD
        have hpq : p∉({q}:Finset ℕ) := by simpa using hne
        simpa only [level,prod_insert hpq,prod_singleton] using h
      have hp13:=eligible_short_ge ((mem_powerset.mp (mem_filter.mp hd).1) hp)
      have hq13:=eligible_short_ge ((mem_powerset.mp (mem_filter.mp hd).1) hq)
      have hh:=short_prime_pair hpr hqr hp13 hq13 hne
      exact (not_le_of_gt h221) (hh.trans ((Nat.le_of_dvd (label_level_pos hd) hlev).trans (label_level_le hd)))
    by_cases he : d=∅
    · simp [he]
    · have hne: d.Nonempty:=Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨p,hp⟩:=hne
      have hd' : d={p} := by ext q;simp only [mem_singleton];exact ⟨fun h=> hall q p h hp,fun h=> h.symm ▸ hp⟩
      rw [hd']
      exact mem_insert_of_mem (mem_image_of_mem _ ((mem_powerset.mp (mem_filter.mp hd).1) hp))
  · intro hd
    rcases mem_insert.mp hd with rfl|hd'
    · unfold labels;refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa using hU⟩
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hd'
      unfold labels
      exact mem_filter.mpr ⟨mem_powerset.mpr (by simpa),by simpa using Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩

theorem short_colMass {N U : ℕ} (hU : 1≤ U) (h221 : U<221) :
    columnMass (labels 1155 N U) colH=1+∑ p∈eligible 1155 N U,1/((p:ℝ)-2) := by
  unfold columnMass
  rw [short_labels_singleton hU h221,sum_insert]
  · rw [sum_image]
    · have h₀ : (colH ∅)^2=1 := by simp [colH]
      rw [h₀]
      apply congrArg ((1:ℝ)+·)
      apply sum_congr rfl
      intro p hp
      unfold colH
      simp only [prod_singleton,localH]
      have h3 : (3:ℝ)≤ p := by exact_mod_cast (mem_filter.mp hp).2.2.1
      rw [div_pow,one_pow,sq_sqrt (by linarith : 0≤(p:ℝ)-2)]
    · intro x hx y hy h;exact (singleton_inj.mp h)
  · intro h
    obtain ⟨p,hp,he⟩:=mem_image.mp h
    have hh : p∈({p}:Finset ℕ) := mem_singleton_self _
    rw [he] at hh
    simpa using hh

end
end Second.Frames






