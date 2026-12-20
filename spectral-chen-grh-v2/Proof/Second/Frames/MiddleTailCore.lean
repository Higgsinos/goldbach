import Second.Frames.CompactProducts
import Second.Frames.CompactCount
import Mathlib.Algebra.BigOperators.Module
import Second.Frames.MiddleTriple
import Second.Frames.MiddleMomentDelta

/-! Euler products for the middle column moments. The prime factors through
293 are evaluated by exact rationals; the remaining odd factors are bounded
by the two positive telescoping tails. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def middleLocal (k : ℕ) (p : ℕ) : ℝ :=
  if k=0 then 1/((p:ℝ)*(p-2)) else
  if k=1 then 1/(√(p:ℝ)*(p-2)) else
  if k=2 then ((p:ℝ)-1)/(((p:ℝ)-2)*p^2) else
    ((p:ℝ)-1)/(((p:ℝ)-2)*p*√(p:ℝ))

def middleLocalRat (k p : ℕ) : ℚ :=
  if k=0 then 1/((p:ℚ)*(p-2)) else
  if k=1 then 1000/((Nat.sqrt (1000000*p):ℚ)*(p-2)) else
  if k=2 then ((p:ℚ)-1)/(((p:ℚ)-2)*p^2) else
    (1000*((p:ℚ)-1))/(((p:ℚ)-2)*p*(Nat.sqrt (1000000*p):ℚ))

theorem middleLocal_nonneg (k : ℕ) {p : ℕ} (hp : 7≤ p) : 0≤ middleLocal k p := by
  have h : (7:ℝ)≤ p := by exact_mod_cast hp
  have h1 : 0<(p:ℝ)-1 := by linarith
  have h2 : 0<(p:ℝ)-2 := by linarith
  unfold middleLocal
  split_ifs <;> positivity

theorem middleLocalRat_upper (k : ℕ) {p : ℕ} (hp : 7≤ p) : middleLocal k p≤(middleLocalRat k p:ℝ) := by
  have h : (7:ℝ)≤ p := by exact_mod_cast hp
  have h1 : 0<(p:ℝ)-1 := by linarith
  have h2 : 0<(p:ℝ)-2 := by linarith
  let s:=Nat.sqrt (1000000*p)
  have hs : (s:ℝ)≤1000*√(p:ℝ) := by
    have hz : s^2≤1000000*p := Nat.sqrt_le' _
    have hz' : (s:ℝ)^2≤1000000*(p:ℝ) := by exact_mod_cast hz
    nlinarith only [hz',sq_sqrt (show 0≤(p:ℝ) by positivity),sqrt_nonneg (p:ℝ),show 0≤(s:ℝ) by positivity]
  have hs0 : 0< s := Nat.sqrt_pos.mpr (by positivity)
  have hs' : (0:ℝ)< s := by exact_mod_cast hs0
  unfold middleLocal middleLocalRat
  split_ifs <;> push_cast
  · rfl
  · change 1/(√(p:ℝ)*(p-2))≤1000/((s:ℝ)*(p-2))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0≤(p:ℝ)-2 by linarith)]
  · rfl
  · change ((p:ℝ)-1)/(((p:ℝ)-2)*p*√(p:ℝ))≤1000*((p:ℝ)-1)/(((p:ℝ)-2)*p*s)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh:=mul_le_mul_of_nonneg_right hs (show 0≤((p:ℝ)-1)*((p:ℝ)-2)*p by positivity)
    convert hh using 1 <;> ring

def middleProdBound (k : ℕ) : ℚ := if k=0 then 1.06456 else if k=1 then 1.26230 else if k=2 then 1.05810 else 1.23955

theorem middle_prod_checked (k : Fin 4) : (∏ p∈compactPrimes,(1+middleLocalRat k p))≤ middleProdBound k := by fin_cases k <;> decide +kernel

theorem middleSmallProd (P : Finset ℕ) (k : Fin 4) (hP : ∀ p∈P,p.Prime ∧ 7≤ p ∧ p<300) :
    (∏ p∈P,(1+middleLocal k p))≤(middleProdBound k:ℝ) := by
  have hsub : P⊆compactPrimes := fun p hp=>compact_coverage (hP p hp).2.1 (hP p hp).2.2 (hP p hp).1
  refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp=>add_nonneg zero_le_one (middleLocal_nonneg k (hP p hp).2.1)) (fun p hp hnot=>by linarith [middleLocal_nonneg k (compact_coords hp).1])).trans ?_
  refine (prod_le_prod₀ (fun p hp=>add_nonneg zero_le_one (middleLocal_nonneg k (compact_coords hp).1))
    (fun p hp=>add_le_add_right (middleLocalRat_upper k (compact_coords hp).1) 1)).trans ?_
  exact_mod_cast middle_prod_checked k

theorem middleLocal_euler {p : ℕ} (hp : 7≤ p) : middleLocal 2 p≤ middleLocal 0 p := by
  have h : (7:ℝ)≤ p := by exact_mod_cast hp
  have h1 : 0<(p:ℝ)-1 := by linarith
  have h2 : 0<(p:ℝ)-2 := by linarith
  change ((p:ℝ)-1)/(((p:ℝ)-2)*p^2)≤1/((p:ℝ)*(p-2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0≤(p:ℝ)*((p:ℝ)-2) by positivity]

theorem middleLocal_root {p : ℕ} (hp : 7≤ p) : middleLocal 3 p≤ middleLocal 1 p := by
  have h : (7:ℝ)≤ p := by exact_mod_cast hp
  have h1 : 0<(p:ℝ)-1 := by linarith
  have h2 : 0<(p:ℝ)-2 := by linarith
  change ((p:ℝ)-1)/(((p:ℝ)-2)*p*√(p:ℝ))≤1/(√(p:ℝ)*(p-2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0≤√(p:ℝ)*((p:ℝ)-2) by positivity]

theorem middleTailProd (P : Finset ℕ) (k : Fin 4) {U : ℕ} (hU : 149≤ U)
    (hP : ∀ p∈P,p.Prime ∧ 300≤ p ∧ p≤ U) :
    (∏ p∈P,(1+middleLocal k p))≤ if k.val%2=0 then (1.00168:ℝ) else 1.061 := by
  have h7 (p : ℕ) (hp : p∈P) : 7≤ p := by have hh:=(hP p hp).2.1; omega
  have ho : ∀ p∈P,Odd p ∧ 301≤ p ∧ p≤2*U+1 := by
    intro p hp
    obtain ⟨hpr,ha,hb⟩:=hP p hp
    have hh:=hpr.odd_of_ne_two (by omega)
    refine ⟨hh,?_,by omega⟩
    obtain ⟨j,hj⟩:=hh
    omega
  have hT0 : (∑ p∈P,middleLocal 0 p)≤(eulerTail 149)/2 := by
    apply odd_tail P hU ho _ (fun n=>eulerTail n/2) _ _ (by unfold eulerTail; positivity)
    · intro n hn
      have h:=euler_tail_local n hn
      change 1/(((2*n+1:ℕ):ℝ)*(((2*n+1:ℕ):ℝ)-2))≤eulerTail (n-1)/2-eulerTail n/2
      push_cast
      have h' :=div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)
      convert h' using 1 <;> ring
    · intro n hn
      exact middleLocal_nonneg 0 (by omega)
  have hT1 : (∑ p∈P,middleLocal 1 p)≤(rootTail 149)/2 := by
    apply odd_tail P hU ho _ (fun n=>rootTail n/2) _ _ (by unfold rootTail; positivity)
    · intro n hn
      have h:=root_tail_local n hn
      change 1/(√((2*n+1:ℕ):ℝ)*(((2*n+1:ℕ):ℝ)-2))≤rootTail (n-1)/2-rootTail n/2
      push_cast
      have h' :=div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)
      convert h' using 1 <;> ring
    · intro n hn
      exact middleLocal_nonneg 1 (by omega)
  have h0 : exp (eulerTail 149/2)≤(1.00168:ℝ) := by
    unfold eulerTail
    exact (exp_bound' (x:=1/(2*(149:ℝ)+1)/2) (by norm_num) (by norm_num) (n:=4) (by decide)).trans (by norm_num [sum_range_succ])
  have h1 : exp (rootTail 149/2)≤(1.061:ℝ) := by
    have hs : (17.29:ℝ)≤√299 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h : rootTail 149/2≤0.05813 := by
      unfold rootTail
      norm_num
      have hh:=div_le_div_of_nonneg_left (show (0:ℝ)≤2.01 by norm_num) (show (0:ℝ)<17.29 by norm_num) hs
      linarith
    exact (exp_le_exp.mpr h).trans ((exp_bound' (x:=0.05813) (by norm_num) (by norm_num) (n:=4) (by decide)).trans (by norm_num [sum_range_succ]))
  refine (prod_exp_bound P _ (fun p hp=>middleLocal_nonneg k (h7 p hp))).trans ?_
  fin_cases k
  · exact (exp_le_exp.mpr hT0).trans h0
  · exact (exp_le_exp.mpr hT1).trans h1
  · exact (exp_le_exp.mpr ((sum_le_sum fun p hp=>middleLocal_euler (h7 p hp)).trans hT0)).trans h0
  · exact (exp_le_exp.mpr ((sum_le_sum fun p hp=>middleLocal_root (h7 p hp)).trans hT1)).trans h1

theorem middleProd_actual (P : Finset ℕ) (k : Fin 4) {U : ℕ} (hU : 149≤ U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤ p ∧ p≤ U) :
    (∏ p∈P,(1+middleLocal k p))≤(middleProdBound k:ℝ)*(if k.val%2=0 then 1.00168 else 1.061) := by
  rw [←prod_filter_mul_prod_filter_not P (fun p=>p<300)]
  apply mul_le_mul
  · exact middleSmallProd _ k (fun p hp=>⟨(hP p (mem_filter.mp hp).1).1,(hP p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩)
  · exact middleTailProd _ k hU (fun p hp=>⟨(hP p (mem_filter.mp hp).1).1,le_of_not_gt (mem_filter.mp hp).2,(hP p (mem_filter.mp hp).1).2.2⟩)
  · exact prod_nonneg fun p hp=>add_nonneg zero_le_one (middleLocal_nonneg k (hP p (mem_filter.mp hp).1).2.1)
  · fin_cases k <;> norm_num [middleProdBound]

end
end Second.Frames

/-! The reciprocal square-root moment of the complete coprime residue
classes. Partial summation retains the same absolute count error. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def coprimeIndicator (n : ℕ) : ℝ := if n.Coprime 30 then 1 else 0

theorem indicator_count (n : ℕ) : (∑ k∈range (n+1),coprimeIndicator k)=((coprime30Range n).card:ℝ) := by
  rw [coprime30Range_eq]
  unfold coprimeIndicator
  simp [←sum_filter]

theorem sqrtDifference {n : ℕ} (hn : 0< n) :
    (n:ℝ)*(1/√(n:ℝ)-1/√((n+1:ℕ):ℝ))≤√((n+1:ℕ):ℝ)-√(n:ℝ) := by
  let a:=√(n:ℝ)
  let b:=√((n+1:ℕ):ℝ)
  have ha : 0< a := sqrt_pos.2 (by exact_mod_cast hn)
  have hb : 0< b := sqrt_pos.2 (by positivity)
  have hab : a≤ b := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  change (n:ℝ)*(1/a-1/b)≤ b-a
  have h2 : (n:ℝ)=a*a := (mul_self_sqrt (by positivity)).symm
  rw [h2]
  have h : a*(1/a-1/b)=(b-a)/b := by field_simp [ha.ne',hb.ne'] <;> ring
  rw [mul_assoc,h]
  have hh:=mul_le_mul_of_nonneg_right hab (div_nonneg (sub_nonneg.mpr hab) hb.le)
  refine hh.trans_eq ?_
  field_simp [hb.ne']

theorem diff_sum_Ico (f : ℕ→ℝ) (n : ℕ) (hn : 1≤ n) :
    (∑ i∈Ico 1 n,(f i-f (i+1)))=f 1-f n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn,ih]; ring

theorem coprime30_recipRoot (n : ℕ) : (∑ k∈coprime30Range n,1/√(k:ℝ))≤(8/15)*√(n:ℝ)+1 := by
  by_cases hn : n=0
  · subst n; norm_num [coprime30Range]
  have hn0 : 0< n := Nat.pos_of_ne_zero hn
  let f (i : ℕ):ℝ:=1/√(i:ℝ)
  have he : (∑ k∈coprime30Range n,1/√(k:ℝ))=∑ k∈Ico 1 (n+1),f k*coprimeIndicator k := by
    unfold coprime30Range coprimeIndicator f
    rw [Ico_add_one_right_eq_Icc,sum_filter]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> ring
  rw [he]
  have hp:=sum_Ico_by_parts f coprimeIndicator (show 1< n+1 by omega)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at hp
  have hg : (∑ i∈range 1,coprimeIndicator i)=0 := by simp [coprimeIndicator]
  rw [hg,mul_zero,sub_zero] at hp
  rw [hp,sub_eq_add_neg,←sum_neg_distrib]
  have hm (i : ℕ) (hi : i∈Ico 1 n) : 0≤ f i-f (i+1) := by
    have h0 : 0<√(i:ℝ) := sqrt_pos.2 (by have h:=(mem_Ico.mp hi).1; exact_mod_cast (show 0< i by omega))
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one h0 (sqrt_le_sqrt (by exact_mod_cast Nat.le_succ i)))
  have hmain :=mul_le_mul_of_nonneg_left (coprime30Range_count n) (show 0≤ f n by unfold f; positivity)
  rw [←indicator_count] at hmain
  have hterms :=sum_le_sum (s:=Ico 1 n) (f:=fun i=>-((f (i+1)-f i)*(∑ j∈range (i+1),coprimeIndicator j)))
    (g:=fun i=>(f i-f (i+1))*((4/15:ℝ)*i+1)) (fun i hi=>by
      rw [←neg_mul,neg_sub,indicator_count]
      exact mul_le_mul_of_nonneg_left (coprime30Range_count i) (hm i hi))
  refine (add_le_add hmain hterms).trans ?_
  have hsum : (∑ i∈Ico 1 n,(f i-f (i+1))*((4/15:ℝ)*i+1))=
      (4/15)*(∑ i∈Ico 1 n,(i:ℝ)*(f i-f (i+1)))+(∑ i∈Ico 1 n,(f i-f (i+1))) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i hi=>by ring
  rw [hsum,diff_sum_Ico f n (by omega)]
  have htel : (∑ i∈Ico 1 n,(i:ℝ)*(f i-f (i+1)))≤√(n:ℝ)-1 := by
    refine (sum_le_sum (fun i hi=>sqrtDifference (show 0< i by have h:=(mem_Ico.mp hi).1; omega))).trans_eq ?_
    have he : (∑ i∈Ico 1 n,(√((i+1:ℕ):ℝ)-√(i:ℝ)))=-(∑ i∈Ico 1 n,(√(i:ℝ)-√((i+1:ℕ):ℝ))) := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi=>by ring
    rw [he,diff_sum_Ico (fun i=>√(i:ℝ)) n (by omega)]
    norm_num
  have hfn : f n*(n:ℝ)=√(n:ℝ) := by
    unfold f
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (sqrt_pos.2 (by exact_mod_cast hn0)).ne',mul_self_sqrt (by positivity)]
  have hf1 : f 1=1 := by norm_num [f]
  rw [mul_add,←mul_assoc,mul_comm (f n) (4/15),mul_assoc,hfn,hf1]
  linarith only [htel]

end
end Second.Frames

/-! Explicit lower column trace in the upper middle cells. The omitted
radical terms are retained with their negative square-root remainder. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1500000

theorem column_trace_middle_aux {K N U : ℕ} (hKN : 0< K*N) (h2 : 2∣K*N)
    (h3 : 3∣K) (h5 : 5∣K) (hU : 300≤ U)
    (hlog : (∑ p∈eligible K N U,lossTerm p)≤0.17)
    (hroot : (∑ r∈(eligible K N U).powerset,traceRootWeight r)≤1.36) :
    densityProduct (K*N).primeFactors*(traceEuler (eligible K N U)*(log U+2.05)-32*1.36/√(U:ℝ))≤
      columnMass (labels K N U) colH := by
  let P:=eligible K N U
  let J:=labels K N U
  let D:=(K*N).primeFactors
  let ρ:=densityProduct D
  have hP (p : ℕ) (hp : p∈P) : 3≤ p := (mem_filter.mp hp).2.2.1
  have hρ : 0≤ρ := densityProduct_nonneg (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
  have hE := traceEuler_one hP
  have hU' : 0<(U:ℝ) := by exact_mod_cast (show 0< U by omega)
  have hsqrtU:=sqrt_pos.2 hU'
  let A (r : Finset ℕ):=traceWeight r*(log U-log (level r)+2.22)-32/√(U:ℝ)*traceRootWeight r
  have hsingle (r : Finset ℕ) (hr : r∈J) :
      ρ*A r≤(labelWeight r/(level r:ℝ))*coprimeH D (U/level r) := by
    have hlev : 0< level r := label_level_pos hr
    have hlev' : (0:ℝ)< level r := by exact_mod_cast hlev
    have hx : 0<(U:ℝ)/level r := div_pos hU' hlev'
    have hh:=H30_lower hx
    rw [floor_div_nat (U:ℝ) hU'.le hlev,Nat.floor_natCast] at hh
    have hh':=coprimeH_extend (base30_subset_factors hKN h2 h3 h5)
      (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le) (U/level r) _ hh
    have htw:=traceWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) hP
    rw [log_div hU'.ne' hlev'.ne',Real.sqrt_div hU'.le] at hh'
    have he : 32/(√(U:ℝ)/√(level r:ℝ))=32/√(U:ℝ)*√(level r:ℝ) := by
      rw [div_div_eq_mul_div]
      ring
    rw [he] at hh'
    rw [traceWeight_eq hr]
    refine (mul_le_mul_of_nonneg_left hh' htw).trans_eq' ?_
    unfold A traceRootWeight
    ring
  have hmain:=(sum_le_sum hsingle).trans (column_convolution hKN h2)
  rw [←mul_sum] at hmain
  have htail : (∑ r∈P.powerset,A r)≤∑ r∈J,A r := by
    have hsub : J⊆P.powerset := filter_subset _ _
    refine sum_le_sum_of_subset_of_nonpos hsub fun r hr hnot=>?_
    have hlarge : U< level r := Nat.lt_of_not_ge (fun h=>hnot (mem_filter.mpr ⟨hr,h⟩))
    have hlarge' : (U:ℝ)≤ level r := by exact_mod_cast hlarge.le
    have hL:=log_le_log hU' hlarge'
    have hsq:=sqrt_le_sqrt hlarge'
    have htw:=traceWeight_nonneg (mem_powerset.mp hr) hP
    have hfee : (32:ℝ)≤32/√(U:ℝ)*√(level r:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hsqrtU]
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    unfold A traceRootWeight
    have h := mul_le_mul_of_nonneg_left (show log U-log (level r)+2.22≤32/√(U:ℝ)*√(level r:ℝ) by linarith) htw
    nlinarith only [h]
  have hbelow:=(mul_le_mul_of_nonneg_left htail hρ).trans hmain
  have hsum : (∑ r∈P.powerset,A r)=traceEuler P*(log U+2.22-∑ p∈P,lossTerm p)-32/√(U:ℝ)*∑ r∈P.powerset,traceRootWeight r := by
    unfold A
    simp only [sum_sub_distrib,mul_add,mul_sub,sum_add_distrib,←sum_mul,←mul_sum,
      traceWeight_total,traceEuler_logmoment hP,lossTerm]
    ring
  rw [hsum] at hbelow
  have hfee :=mul_le_mul_of_nonneg_left hroot (show 0≤(32:ℝ)/√(U:ℝ) by positivity)
  have hfee' : (32:ℝ)/√(U:ℝ)*(∑ r∈P.powerset,traceRootWeight r)≤32*1.36/√(U:ℝ) := hfee.trans_eq (by ring)
  have hlog' :=mul_le_mul_of_nonneg_left (show log U+2.05≤ log U+2.22-∑ p∈P,lossTerm p by linarith) (show 0≤ traceEuler P by linarith [hE])
  apply le_trans (mul_le_mul_of_nonneg_left _ hρ) hbelow
  linarith only [hfee',hlog']

theorem middleTraceRoot_bound {P : Finset ℕ} {U : ℕ} (hU : 149≤ U)
    (hP : ∀ p∈P,p.Prime ∧ 7≤ p ∧ p≤ U) :
    (∑ r∈P.powerset,traceRootWeight r)≤1.36 := by
  have h3 : ∀ p∈P,3≤ p := fun p hp=>by have h:=(hP p hp).2.1; omega
  rw [sum_congr rfl (fun r hr=>traceRootWeight_prod (mem_powerset.mp hr) h3)]
  rw [←show (∏ p∈P,(1+1/(√(p:ℝ)*((p:ℝ)-2))))=∑ r∈P.powerset,∏ p∈r,1/(√(p:ℝ)*((p:ℝ)-2)) by
    simp only [add_comm (1:ℝ),prod_add,prod_const_one,mul_one]]
  have h:=middleProd_actual P ⟨1,by decide⟩ hU hP
  change (∏ p∈P,(1+1/(√(p:ℝ)*((p:ℝ)-2))))≤_ at h
  refine h.trans ?_
  norm_num [middleProdBound]

theorem eligible_15_30 (U : ℕ) : eligible 15 1 U=eligible 30 1 U := by
  ext p
  simp only [eligible,mem_filter,mul_one]
  constructor
  · rintro ⟨hU,hp,h3,hnd⟩
    refine ⟨hU,hp,h3,?_⟩
    intro hd
    rw [show (30:ℕ)=2*15 by decide,hp.dvd_mul] at hd
    rcases hd with h|h
    · have h2:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h;omega
    · exact hnd h
  · rintro ⟨hU,hp,h3,hnd⟩
    exact ⟨hU,hp,h3,fun hd=>hnd (hd.trans (by decide : 15∣30))⟩

theorem middleTrace_lower {U : ℕ} (hU : 300≤ U) :
    (4/15:ℝ)*(1.0645*(log U+2.05)-32*1.36/√(U:ℝ))≤ columnMass (labels 15 1 U) colH := by
  let P:=eligible 30 1 U
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 7≤ p ∧ p≤ U :=
    ⟨(mem_filter.mp hp).2.1,eligible_ge_seven (by decide : 3∣30) (by decide : 5∣30) hp,by simpa using (mem_filter.mp hp).1⟩
  have hlog:=compact_loss_total (show 149≤ U by omega) hP
  have hroot:=middleTraceRoot_bound (show 149≤ U by omega) hP
  have h :=column_trace_middle_aux (K:=30) (N:=1) (by decide) (by decide) (by decide) (by decide) hU hlog hroot
  have hsub : compactPrimes⊆P := by
    intro p hp
    have hh:=(compact_coords hp).1
    have hchecked : ∀ q∈compactPrimes,q.Prime ∧ q≤293 ∧ ¬q∣30 := by decide +kernel
    obtain ⟨hpr,hpU,hnd⟩:=hchecked p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,by omega,by simpa⟩
  have hE : (1.0645:ℝ)≤ traceEuler P := by
    have hsmall : (1.0645:ℝ)≤ traceEuler compactPrimes := by norm_num [traceEuler,traceLocal,compactPrimes,prod_insert]
    refine hsmall.trans ?_
    unfold traceEuler
    exact prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp=>add_nonneg zero_le_one (traceLocal_nonneg (by have hh:=(compact_coords hp).1;omega)))
      (fun p hp _=>by have h:=(hP p hp).2.1;linarith [traceLocal_nonneg (show 3≤ p by omega)])
  have hD : densityProduct ((30*1:ℕ).primeFactors)=4/15 := by
    rw [show (30*1:ℕ).primeFactors=({2,3,5}:Finset ℕ) by decide +kernel]
    norm_num [densityProduct,prod_insert]
  rw [hD] at h
  have hL : 0≤ log (U:ℝ)+2.05 := by linarith [log_natCast_nonneg U]
  have hBound :=mul_le_mul_of_nonneg_right hE hL
  have hlabel : labels 15 1 U=labels 30 1 U := by unfold labels; rw [eligible_15_30 U]
  rw [hlabel]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hBound _) (by norm_num)).trans h

end
end Second.Frames

/-! The positive totient moments of the actual squarefree labels. The
unit residue estimate is applied only after expanding the genuine
radical coefficient. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 1500000

theorem phiWeight_prod {K N U : ℕ} {d : Finset ℕ} (hd : d∈labels K N U) :
    phiWeight d=∏ p∈d,((p:ℝ)-1)/((p:ℝ)-2) := by
  unfold phiWeight
  rw [labelWeight_prod hd,card_level (fun p hp=>(prime_mem_label hd hp).1),Nat.cast_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.totient_prime (prime_mem_label hd hp).1,Nat.cast_sub (by have h:=(prime_mem_label hd hp).1.two_le;omega)]
  ring

theorem phiWeight_radical {K N U : ℕ} {d : Finset ℕ} (hd : d∈labels K N U) : phiWeight d=radicalCoefficient d := by
  rw [phiWeight_prod hd]
  unfold radicalCoefficient
  apply prod_congr rfl
  intro p hp
  have hp' : (3:ℝ)≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  field_simp [show (p:ℝ)-2≠0 by linarith]
  ring

theorem phiWeight_expand {K N U : ℕ} {d : Finset ℕ} (hd : d∈labels K N U) :
    phiWeight d=∑ r∈d.powerset,labelWeight r := by rw [phiWeight_radical hd,radicalCoefficient_expand hd]

def phiRootWeight (d : Finset ℕ) : ℝ := phiWeight d/√(level d)

def phiMomentWeight (k : Fin 4) (d : Finset ℕ) : ℝ :=
  if k.val=0 then traceWeight d else if k.val=1 then traceRootWeight d else
  if k.val=2 then phiWeight d/(level d:ℝ)^2 else phiWeight d/((level d:ℝ)*√(level d))

theorem phiMomentWeight_prod {K N U : ℕ} {d : Finset ℕ} (hd : d∈labels K N U) (k : Fin 4) :
    phiMomentWeight k d=∏ p∈d,middleLocal k p := by
  fin_cases k
  · rfl
  · have h:=traceRootWeight_prod (P:=d) (r:=d) (by simp) (fun p hp=>(prime_mem_label hd hp).2.1)
    exact h
  · unfold phiMomentWeight
    norm_num
    rw [phiWeight_prod hd]
    unfold level
    rw [Nat.cast_prod,←prod_pow,←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    change ((p:ℝ)-1)/((p:ℝ)-2)/(p:ℝ)^2=((p:ℝ)-1)/(((p:ℝ)-2)*p^2)
    rw [div_div]
  · unfold phiMomentWeight
    norm_num
    rw [phiWeight_prod hd]
    unfold level
    rw [Nat.cast_prod,sqrt_prod d (fun p _=>by positivity),←prod_mul_distrib,←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    change ((p:ℝ)-1)/((p:ℝ)-2)/((p:ℝ)*√(p:ℝ))=((p:ℝ)-1)/(((p:ℝ)-2)*p*√(p:ℝ))
    rw [div_div,mul_assoc]

theorem phiMomentWeight_total {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤ U) (k : Fin 4) :
    (∑ d∈labels K N U,phiMomentWeight k d)≤(if k.val=0 then 1.068 else if k.val=1 then 1.36 else if k.val=2 then 1.06 else 1.336) := by
  let P:=eligible K N U
  have hP (p : ℕ) (hp : p∈P) : p.Prime ∧ 7≤ p ∧ p≤ U :=
    ⟨(mem_filter.mp hp).2.1,eligible_ge_seven h3 h5 hp,by simpa using (mem_filter.mp hp).1⟩
  rw [sum_congr rfl (fun d hd=>phiMomentWeight_prod hd k)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d hd _=>prod_nonneg (fun p hp=>middleLocal_nonneg k (hP p ((mem_powerset.mp hd) hp)).2.1))).trans ?_
  rw [←show (∏ p∈P,(1+middleLocal k p))=∑ d∈P.powerset,∏ p∈d,middleLocal k p by simp only [add_comm (1:ℝ),prod_add,prod_const_one,mul_one]]
  refine (middleProd_actual P k hU hP).trans ?_
  fin_cases k <;> norm_num [middleProdBound]

end
end Second.Frames

/-! In each fixed-radical multiple class, transport to the genuine unit
integers modulo thirty. The outer multiplier is untouched. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 2000000

def phiInner (half : Bool) (K N U : ℕ) (g : Finset ℕ) : ℝ :=
  ∑ j∈(labels K N U).filter (fun j=>level g*level j≤ U),phiWeight j/(if half then √(level j) else 1)

theorem labelWeight_sqrt {K N U : ℕ} {r : Finset ℕ} (hr : r∈labels K N U) :
    labelWeight r/√(level r)=traceRootWeight r := by
  have hp : 0<(level r:ℝ) := by exact_mod_cast label_level_pos hr
  have hs:=sqrt_pos.2 hp
  unfold traceRootWeight
  rw [←traceWeight_eq hr]
  field_simp [hs.ne',hp.ne']
  rw [sq_sqrt hp.le]

theorem column_multiples_root30 {K N U : ℕ} {g r : Finset ℕ}
    (h3 : 3∣K) (h5 : 5∣K) (hg : g∈labels K N U) (hr : r∈labels K N U) :
    (∑ j∈columnMultiples K N U g r,1/√(level j))≤
      1/√(level r)*((8/15)*√((U:ℝ)/(level g*level r))+1) := by
  let S:=columnMultiples K N U g r
  let F (j : Finset ℕ):=level (j\r)
  have hprod (j : Finset ℕ) (hj : j∈S) : level r*F j=level j := by
    obtain ⟨hj',hcap,hsub⟩:=mem_filter.mp hj
    unfold F
    rw [←disjoint_level,union_sdiff_of_subset hsub]
    exact disjoint_left.mpr (by simp +contextual)
  have hinj : Set.InjOn F ↑S := by
    intro j hj j' hj' he
    obtain ⟨hj₁,_,hj₂⟩:=mem_filter.mp hj
    obtain ⟨hj₁',_,hj₂'⟩:=mem_filter.mp hj'
    have hp : (level (j\r)).primeFactors=j\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁ (sdiff_subset hp)).1)
    have hp' : (level (j'\r)).primeFactors=j'\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁' (sdiff_subset hp)).1)
    change level (j\r)=level (j'\r) at he
    have hsd := hp.symm.trans ((congrArg Nat.primeFactors he).trans hp')
    rw [←union_sdiff_of_subset hj₂,hsd,union_sdiff_of_subset hj₂']
  have hmap : S.image F⊆coprime30Range (U/(level g*level r)) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hp
    obtain ⟨hj',hcap,hsub⟩:=mem_filter.mp hj
    have hpos := label_level_pos (labels_of_subset hj' (sdiff_subset : j\r⊆j))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,?_⟩,label_coprime30 h3 h5 (labels_of_subset hj' sdiff_subset)⟩
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (label_level_pos hg) (label_level_pos hr))).mpr
    rw [show F j*(level g*level r)=level g*(level r*F j) by ring,hprod j hj]
    exact hcap
  have hg' : (0:ℝ)< level g := by exact_mod_cast label_level_pos hg
  have hr' : (0:ℝ)< level r := by exact_mod_cast label_level_pos hr
  have hdiv : ((U/(level g*level r):ℕ):ℝ)≤(U:ℝ)/(level g*level r) := by
    apply (le_div_iff₀ (mul_pos hg' hr')).mpr
    exact_mod_cast Nat.div_mul_le_self U (level g*level r)
  have hsum :=sum_le_sum_of_injOn (f:=fun j=>1/√(level j)) (g:=fun m : ℕ=>1/√(level r)*(1/√(m:ℝ)))
    F hinj hmap (fun j hj=>by rw [←hprod j hj,Nat.cast_mul,sqrt_mul hr'.le];ring_nf; rfl)
    (fun _ _ _=>by positivity)
  rw [←mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ((coprime30_recipRoot _).trans ?_) (by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hdiv) (by norm_num)) le_rfl

theorem phiInner_full_bound {K N U : ℕ} {g : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤ U)
    (hg : g∈labels K N U) : phiInner false K N U g≤0.285*((U:ℝ)/level g)+1.632*√((U:ℝ)/level g) := by
  let J:=labels K N U
  let T:=J.filter (fun j=>level g*level j≤ U)
  let x:=(U:ℝ)/level g
  have hg' : 0<(level g:ℝ) := by exact_mod_cast label_level_pos hg
  have hx : 0≤ x := by unfold x;positivity
  unfold phiInner
  simp only [Bool.false_eq_true,ite_false,div_one]
  have hsum (j : Finset ℕ) (hj : j∈T) : phiWeight j=∑ r∈J,if r⊆j then labelWeight r else 0 := by
    have hd:=(mem_filter.mp hj).1
    rw [phiWeight_expand hd,←sum_filter]
    have hpow : j.powerset=J.filter (fun r=>r⊆j) := by
      ext r; simp only [mem_powerset,mem_filter]
      exact ⟨fun hr=>⟨labels_of_subset hd hr,hr⟩,And.right⟩
    rw [hpow]
  change (∑ j∈T,phiWeight j)≤_
  rw [sum_congr rfl hsum,sum_comm]
  have hentry (r : Finset ℕ) (hr : r∈J) :
      (∑ j∈T,if r⊆j then labelWeight r else 0)≤(4/15)*x*traceWeight r+√x*traceRootWeight r := by
    have he : T.filter (fun j=>r⊆j)=columnMultiples K N U g r := by ext j;simp [T,J,columnMultiples,and_assoc]
    rw [←sum_filter,he,sum_const,nsmul_eq_mul]
    have hr' : 0<(level r:ℝ) := by exact_mod_cast label_level_pos hr
    have hnn :=labelWeight_nonneg r
    by_cases hc : level g*level r≤ U
    · have h:=mul_le_mul_of_nonneg_right (column_multiples30 h3 h5 hg hr).1 hnn
      have hcap : (level r:ℝ)≤ x := by unfold x;rw [le_div_iff₀ hg']; exact_mod_cast (by simpa [Nat.mul_comm] using hc)
      have hroot:=sqrt_le_sqrt hcap
      have ht : labelWeight r≤√x*traceRootWeight r := by
        rw [←labelWeight_sqrt hr,←mul_div_assoc]
        apply (le_div_iff₀ (sqrt_pos.2 hr')).mpr
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hroot hnn
      have heq : ((4/15:ℝ)*((U:ℝ)/(level g*level r)))*labelWeight r=(4/15)*x*traceWeight r := by rw [←traceWeight_eq hr]; unfold x;ring
      rw [add_mul,heq] at h
      linarith only [h,ht]
    · rw [compact_multiples_empty hg (lt_of_not_ge hc),card_empty,Nat.cast_zero,zero_mul]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) (traceWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) (fun p hp=>(mem_filter.mp hp).2.2.1))) (by unfold traceRootWeight;positivity [traceWeight_nonneg (mem_powerset.mp (mem_filter.mp hr).1) (fun p hp=>(mem_filter.mp hp).2.2.1)])
  refine (sum_le_sum hentry).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have h0:=phiMomentWeight_total (N:=N) h3 h5 hU ⟨0,by decide⟩
  have h1:=phiMomentWeight_total (N:=N) h3 h5 hU ⟨1,by decide⟩
  change (∑ r∈J,traceWeight r)≤1.068 at h0
  change (∑ r∈J,traceRootWeight r)≤1.36 at h1
  have hbnd:=add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity : 0≤(4/15)*x)) (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg x))
  refine hbnd.trans ?_
  nlinarith only [hx,sqrt_nonneg x]


theorem phiInner_half_bound {K N U : ℕ} {g : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 149≤ U)
    (hg : g∈labels K N U) : phiInner true K N U g≤2*0.285*√((U:ℝ)/level g)+1.632 := by
  let J:=labels K N U
  let T:=J.filter (fun j=>level g*level j≤ U)
  let x:=(U:ℝ)/level g
  have hg' : 0<(level g:ℝ) := by exact_mod_cast label_level_pos hg
  have hx : 0≤ x := by unfold x;positivity
  unfold phiInner
  simp only [ite_true]
  have hsum (j : Finset ℕ) (hj : j∈T) : phiWeight j/√(level j)=∑ r∈J,if r⊆j then labelWeight r/√(level j) else 0 := by
    have hd:=(mem_filter.mp hj).1
    rw [phiWeight_expand hd,sum_div,←sum_filter]
    have hpow : j.powerset=J.filter (fun r=>r⊆j) := by
      ext r; simp only [mem_powerset,mem_filter]
      exact ⟨fun hr=>⟨labels_of_subset hd hr,hr⟩,And.right⟩
    rw [hpow]
  change (∑ j∈T,phiWeight j/√(level j))≤_
  rw [sum_congr rfl hsum,sum_comm]
  have hentry (r : Finset ℕ) (hr : r∈J) :
      (∑ j∈T,if r⊆j then labelWeight r/√(level j) else 0)≤(8/15)*√x*traceWeight r+traceRootWeight r := by
    have he : T.filter (fun j=>r⊆j)=columnMultiples K N U g r := by ext j;simp [T,J,columnMultiples,and_assoc]
    rw [←sum_filter,he]
    simp only [div_eq_mul_inv,←mul_sum]
    have hr' : 0<(level r:ℝ) := by exact_mod_cast label_level_pos hr
    have hnn :=labelWeight_nonneg r
    have h :=mul_le_mul_of_nonneg_left (column_multiples_root30 h3 h5 hg hr) hnn
    simp only [one_div] at h
    refine h.trans_eq ?_
    have hs : √((U:ℝ)/(level g*level r))=√x/√(level r) := by unfold x; rw [←div_div,sqrt_div hx]
    rw [hs,←traceWeight_eq hr,←labelWeight_sqrt hr]
    field_simp [show √(level r:ℝ)≠0 by positivity,hr'.ne']
    ring_nf
    rw [sq_sqrt hr'.le]
  refine (sum_le_sum hentry).trans ?_
  rw [sum_add_distrib,←mul_sum]
  have h0:=phiMomentWeight_total (N:=N) h3 h5 hU ⟨0,by decide⟩
  have h1:=phiMomentWeight_total (N:=N) h3 h5 hU ⟨1,by decide⟩
  change (∑ r∈J,traceWeight r)≤1.068 at h0
  change (∑ r∈J,traceRootWeight r)≤1.36 at h1
  have h:=add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity : 0≤(8/15)*√x)) h1
  refine h.trans ?_
  nlinarith only [sqrt_nonneg x]

theorem phiInner_nonneg (half : Bool) (K N U : ℕ) (g : Finset ℕ) : 0≤ phiInner half K N U g := by
  unfold phiInner
  exact sum_nonneg fun j hj=>div_nonneg (phiWeight_nonneg _) (by split_ifs <;> positivity)
end
end Second.Frames

/-! The reciprocal first moment of the squarefree totient weights. The
positive unit harmonic sum is relaxed to the enclosing cutoff only after
removing its fixed radical. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 2000000

theorem H30_middle_upper (U : ℕ) (hU : 1000≤ U) :
    coprimeH base30 U≤(4/15)*(log U+2.3) := by
  have hU' : (1000:ℝ)≤ U := by exact_mod_cast hU
  have h := (abs_le.mp (H30_approx (x:=(U:ℝ)) (by linarith : (30:ℝ)≤ U))).2
  rw [Nat.floor_natCast] at h
  have hfee : (16:ℝ)/U≤0.016 := (div_le_iff₀ (by linarith : 0<(U:ℝ))).mpr (by linarith)
  linarith only [h,hfee,gamma30_bounds.2]

theorem phiH_multiple_bound {K N U : ℕ} {r : Finset ℕ} (h3 : 3∣K) (h5 : 5∣K) (hr : r∈labels K N U) :
    (∑ j∈(labels K N U).filter (fun j=>r⊆j),1/(level j:ℝ))≤
      (1/(level r:ℝ))*coprimeH base30 U := by
  let S:=(labels K N U).filter (fun j=>r⊆j)
  let F (j : Finset ℕ):=level (j\r)
  have hprod (j : Finset ℕ) (hj : j∈S) : level r*F j=level j := by
    obtain ⟨hj',hsub⟩:=mem_filter.mp hj
    unfold F
    rw [←disjoint_level,union_sdiff_of_subset hsub]
    exact disjoint_left.mpr (by simp +contextual)
  have hinj : Set.InjOn F ↑S := by
    intro j hj j' hj' he
    obtain ⟨hj₁,hj₂⟩:=mem_filter.mp hj
    obtain ⟨hj₁',hj₂'⟩:=mem_filter.mp hj'
    have hp : (level (j\r)).primeFactors=j\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁ (sdiff_subset hp)).1)
    have hp' : (level (j'\r)).primeFactors=j'\r := Nat.primeFactors_prod
      (fun p hp => (prime_mem_label hj₁' (sdiff_subset hp)).1)
    change level (j\r)=level (j'\r) at he
    have hsd := hp.symm.trans ((congrArg Nat.primeFactors he).trans hp')
    rw [←union_sdiff_of_subset hj₂,hsd,union_sdiff_of_subset hj₂']
  have hmap : S.image F⊆coprime30Range U := by
    intro p hp
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hp
    have hj':=(mem_filter.mp hj).1
    have hsub : j\r⊆j := sdiff_subset
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨label_level_pos (labels_of_subset hj' hsub),label_level_le (labels_of_subset hj' hsub)⟩,label_coprime30 h3 h5 (labels_of_subset hj' hsub)⟩
  have hpoint (j : Finset ℕ) (hj : j∈S) : 1/(level j:ℝ)≤1/(level r:ℝ)*(1/(F j:ℝ)) := by
    rw [←hprod j hj,Nat.cast_mul,one_div,mul_inv_rev]
    simp only [div_eq_mul_inv,one_mul,mul_comm]
    exact le_rfl
  have hsum :=sum_le_sum_of_injOn (f:=fun j=>1/(level j:ℝ)) (g:=fun m : ℕ=>1/(level r:ℝ)*(1/(m:ℝ)))
    F hinj hmap hpoint (fun _ _ _=>by positivity)
  rw [←mul_sum,coprime30_eq] at hsum
  exact hsum

theorem phiH_bound {K N U : ℕ} (h3 : 3∣K) (h5 : 5∣K) (hU : 1000≤ U) :
    (∑ d∈labels K N U,phiWeight d/(level d:ℝ))≤0.285*(log U+2.3) := by
  let J:=labels K N U
  have hsum (j : Finset ℕ) (hj : j∈J) : phiWeight j/(level j:ℝ)=∑ r∈J,if r⊆j then labelWeight r/(level j:ℝ) else 0 := by
    rw [phiWeight_expand hj,sum_div,←sum_filter]
    have hpow : j.powerset=J.filter (fun r=>r⊆j) := by
      ext r; simp only [mem_powerset,mem_filter]
      exact ⟨fun hr=>⟨labels_of_subset hj hr,hr⟩,And.right⟩
    rw [hpow]
  change (∑ j∈J,phiWeight j/(level j:ℝ))≤_
  rw [sum_congr rfl hsum,sum_comm]
  have hentry (r : Finset ℕ) (hr : r∈J) :
      (∑ j∈J,if r⊆j then labelWeight r/(level j:ℝ) else 0)≤ traceWeight r*coprimeH base30 U := by
    rw [←sum_filter]
    simp only [div_eq_mul_inv,←mul_sum]
    have h:=mul_le_mul_of_nonneg_left (phiH_multiple_bound h3 h5 hr) (labelWeight_nonneg r)
    simp only [one_div] at h
    refine h.trans_eq ?_
    rw [←traceWeight_eq hr]
    ring
  refine (sum_le_sum hentry).trans ?_
  rw [←sum_mul]
  have h0:=phiMomentWeight_total (N:=N) h3 h5 (show 149≤ U by omega) ⟨0,by decide⟩
  change (∑ r∈J,traceWeight r)≤1.068 at h0
  have hH:=H30_middle_upper U hU
  have hH0 : 0≤ coprimeH base30 U := by unfold coprimeH;positivity
  have hh:=mul_le_mul h0 hH hH0 (by norm_num : (0:ℝ)≤1.068)
  refine hh.trans ?_
  have hlog:=log_natCast_nonneg U
  linarith

end
end Second.Frames

/-! Analytic bounds on the two positive triple moments above the finite
prefix cutoff. Each inner factor is charged using complete unit residue
counts, then the outer reciprocal moments are paid by Euler products. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
set_option maxHeartbeats 3000000

def tailMoment (half : Bool) (K N U : ℕ) : ℝ :=
  ∑ g∈labels K N U,(phiWeight g/(if half then √(level g) else 1))*(phiInner half K N U g)^2

theorem tailMoment_full {K N U : ℕ} (hK3 : 3∣K) (hK5 : 5∣K) (hU : 1000≤ U) {x : ℝ} (hx : (U:ℝ)≤ x) :
    tailMoment false K N U≤
      0.285^2*1.06*x^2+2*0.285*1.632*1.336*x*√x+1.632^2*0.285*(log U+2.3)*x := by
  let J:=labels K N U
  have hx0 : 0≤ x := (Nat.cast_nonneg _).trans hx
  have hh (g : Finset ℕ) (hg : g∈J) :
      phiWeight g*(phiInner false K N U g)^2≤
      0.285^2*x^2*phiMomentWeight 2 g+2*0.285*1.632*x*√x*phiMomentWeight 3 g+
      1.632^2*x*(phiWeight g/(level g:ℝ)) := by
    have hg0 : 0<(level g:ℝ) := by exact_mod_cast label_level_pos hg
    have hdiv:=div_le_div_of_nonneg_right hx hg0.le
    have hs:=sqrt_le_sqrt hdiv
    have h1:=phiInner_full_bound hK3 hK5 (show 149≤ U by omega) hg
    have h2 : phiInner false K N U g≤0.285*(x/level g)+1.632*√(x/level g) := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (mul_le_mul_of_nonneg_left hs (by norm_num)))
    have hsq:=pow_le_pow_left₀ (phiInner_nonneg false K N U g) h2 2
    refine (mul_le_mul_of_nonneg_left hsq (phiWeight_nonneg g)).trans_eq ?_
    have hgr:=sqrt_pos.2 hg0
    unfold phiMomentWeight
    norm_num
    field_simp [hg0.ne',hgr.ne']
    ring_nf
    rw [sq_sqrt hx0,sq_sqrt hg0.le]
    ring
  unfold tailMoment
  simp only [Bool.false_eq_true,ite_false,div_one]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  have h2:=phiMomentWeight_total (N:=N) hK3 hK5 (show 149≤ U by omega) ⟨2,by decide⟩
  have h3:=phiMomentWeight_total (N:=N) hK3 hK5 (show 149≤ U by omega) ⟨3,by decide⟩
  have h1:=phiH_bound (N:=N) hK3 hK5 hU
  change (∑ d∈J,phiMomentWeight 2 d)≤1.06 at h2
  change (∑ d∈J,phiMomentWeight 3 d)≤1.336 at h3
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_le_mul_of_nonneg_left h3 (by positivity))) (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)

theorem tailMoment_half {K N U : ℕ} (hK3 : 3∣K) (hK5 : 5∣K) (hU : 1000≤ U) {x : ℝ} (hx : (U:ℝ)≤ x) :
    tailMoment true K N U≤
      4*0.285^2*1.336*x+4*0.285*1.632*0.285*(log U+2.3)*√x+
      1.632^2*(2*0.285*√x+1.632) := by
  let J:=labels K N U
  have hx0 : 0≤ x := (Nat.cast_nonneg _).trans hx
  have hh (g : Finset ℕ) (hg : g∈J) :
      (phiWeight g/√(level g))*(phiInner true K N U g)^2≤
      4*0.285^2*x*phiMomentWeight 3 g+4*0.285*1.632*√x*(phiWeight g/(level g:ℝ))+
      1.632^2*(phiWeight g/√(level g)) := by
    have hg0 : 0<(level g:ℝ) := by exact_mod_cast label_level_pos hg
    have hs:=sqrt_le_sqrt (div_le_div_of_nonneg_right hx hg0.le)
    have h1:=phiInner_half_bound hK3 hK5 (show 149≤ U by omega) hg
    have h2 : phiInner true K N U g≤2*0.285*√(x/level g)+1.632 := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) le_rfl)
    have hsq:=pow_le_pow_left₀ (phiInner_nonneg true K N U g) h2 2
    refine (mul_le_mul_of_nonneg_left hsq (div_nonneg (phiWeight_nonneg _) (sqrt_nonneg _))).trans_eq ?_
    have hgr:=sqrt_pos.2 hg0
    unfold phiMomentWeight
    norm_num
    field_simp [hg0.ne',hgr.ne']
    ring_nf
    rw [sq_sqrt hx0,sq_sqrt hg0.le]
    have hcube : √(level g:ℝ)^3=√(level g:ℝ)*(level g:ℝ) := by
      rw [show (3:ℕ)=2+1 by decide,pow_succ,sq_sqrt hg0.le]
      ring
    rw [hcube]
    ring
  unfold tailMoment
  simp only [ite_true]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  have h3:=phiMomentWeight_total (N:=N) hK3 hK5 (show 149≤ U by omega) ⟨3,by decide⟩
  have h1:=phiH_bound (N:=N) hK3 hK5 hU
  change (∑ d∈J,phiMomentWeight 3 d)≤1.336 at h3
  have he : (∅:Finset ℕ)∈J := by unfold J labels; simp [level];omega
  have hhalf:=phiInner_half_bound hK3 hK5 (show 149≤ U by omega) he
  have hf : J.filter (fun j=>level (∅:Finset ℕ)*level j≤ U)=J := by ext j;simp only [mem_filter]; exact ⟨And.left,fun hj=>⟨hj,by simpa [level] using label_level_le hj⟩⟩
  unfold phiInner at hhalf
  rw [hf] at hhalf
  simp only [ite_true] at hhalf
  simp only [level,prod_empty,Nat.cast_one,div_one] at hhalf
  have hhalf' :=hhalf.trans (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (by norm_num)) le_rfl)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (mul_le_mul_of_nonneg_left h1 (by positivity))) (mul_le_mul_of_nonneg_left hhalf' (by positivity))).trans_eq (by ring)

end
end Second.Frames

/-! Upper-middle grouped diagonal majorant, with the degree-two kernels
applied at the common maximum logarithmic product. The fixed radical
column bounds remain inside the physical matrix norm. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 3000000

theorem blockP_mono (r : MiddleConstants) (hr : r.checked) (half : Bool) {x y : ℝ} (hx : 0≤ x) (hxy : x≤ y) :
    (if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x)≤
    (if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 y else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 y) := by
  rw [blockP_expand,blockP_expand]
  exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (coeffBlock_nonneg r hr half i)

def tailMode (r : MiddleConstants) (half : Bool) (x : ℝ) : ℝ :=
  if half then blockP1 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x else blockP0 r.J r.R₂3 r.R₄3 r.R₂15 r.R₄15 x

theorem tailMode_nonneg (r : MiddleConstants) (hr : r.checked) (half : Bool) {x : ℝ} (hx : 0≤ x) : 0≤ tailMode r half x := by
  unfold tailMode
  rw [blockP_expand]
  exact sum_nonneg fun i hi=>mul_nonneg (coeffBlock_nonneg r hr half i) (pow_nonneg hx _)

theorem triple_mode_tail {K N U : ℕ} (r : MiddleConstants) (hr : r.checked) (half : Bool) {u : ℝ}
    (hu : log U≤ u) (hU : 0< U) :
    (∑ g∈labels K N U,∑ j∈(labels K N U).filter (fun j=>level g*level j≤ U),
      ∑ k∈(labels K N U).filter (fun k=>level g*level k≤ U),phiWeight g*phiWeight j*phiWeight k*
        (tailMode r half (log ((level g*level j*level k:ℕ):ℝ))/(if half then √((level g*level j*level k:ℕ):ℝ) else 1)))≤
      tailMode r half (2*u)*tailMoment half K N U := by
  let J:=labels K N U
  let T (g : Finset ℕ):=J.filter (fun j=>level g*level j≤ U)
  let W (g : Finset ℕ):ℝ:=phiWeight g/(if half then √(level g) else 1)
  have hW (g : Finset ℕ) : 0≤ W g := by unfold W; exact div_nonneg (phiWeight_nonneg _) (by split_ifs <;> positivity)
  have hlog (g j k : Finset ℕ) (hg : g∈J) (hj : j∈T g) (hk : k∈T g) : log ((level g*level j*level k:ℕ):ℝ)≤2*u := by
    have hg1 : 1≤ level g := label_level_pos hg
    have hj':= (mem_filter.mp hj).2
    have hk':= (mem_filter.mp hk).2
    have hh : level g*level j*level k≤ U*U := by
      calc
        _ ≤ (level g*level j)*(level g*level k) := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right (level k) hg1)
        _ ≤ _ := Nat.mul_le_mul hj' hk'
    have hpos : 0<(level g*level j*level k:ℕ) := Nat.mul_pos (Nat.mul_pos (label_level_pos hg) (label_level_pos (mem_filter.mp hj).1)) (label_level_pos (mem_filter.mp hk).1)
    have h:=log_le_log (by exact_mod_cast hpos) (show ((level g*level j*level k:ℕ):ℝ)≤(U:ℝ)^2 by exact_mod_cast (by simpa [pow_two] using hh))
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hu]
  have hpoint (g j k : Finset ℕ) (hg : g∈J) (hj : j∈T g) (hk : k∈T g) :
      phiWeight g*phiWeight j*phiWeight k*
        (tailMode r half (log ((level g*level j*level k:ℕ):ℝ))/(if half then √((level g*level j*level k:ℕ):ℝ) else 1))≤
      tailMode r half (2*u)*W g*W j*W k := by
    have hh :=blockP_mono r hr half (log_natCast_nonneg _) (hlog g j k hg hj hk)
    change tailMode r half (log ((level g*level j*level k:ℕ):ℝ))≤ tailMode r half (2*u) at hh
    have he : phiWeight g*phiWeight j*phiWeight k*
        (tailMode r half (log ((level g*level j*level k:ℕ):ℝ))/(if half then √((level g*level j*level k:ℕ):ℝ) else 1))=
      W g*W j*W k*tailMode r half (log ((level g*level j*level k:ℕ):ℝ)) := by
      unfold W
      cases half
      · simp only [ite_false,Bool.false_eq_true,div_one]
      · simp only [ite_true]
        push_cast
        rw [sqrt_mul (by positivity : 0≤(level g:ℝ)*(level j:ℝ)),sqrt_mul (by positivity : 0≤(level g:ℝ))]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg (hW _) (hW _)) (hW _))).trans_eq (by ring)
  refine (sum_le_sum (fun g hg=>sum_le_sum (fun j hj=>sum_le_sum (fun k hk=>hpoint g j k hg hj hk)))).trans_eq ?_
  unfold tailMoment phiInner
  change (∑ g∈J,∑ j∈T g,∑ k∈T g,tailMode r half (2*u)*W g*W j*W k)=tailMode r half (2*u)*∑ g∈J,W g*(∑ j∈T g,W j)^2
  simp only [sq,mul_sum,sum_mul]
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  ring

theorem middleDelta_tail (c : Cell) {a σ u : ℝ} (hσ : 0≤σ) (r : MiddleConstants) (hr : r.checked)
    {N U : ℕ} (hU : 0< U) (hu : log U≤ u) :
    middleDeltaBound c a r σ N U≤3*c.b/2*(√σ*exp (-a/2)*tailMode r false (2*u)*tailMoment false 15 N U+
      √r.beta*exp ((c.b-2*c.Y-a)/2)*tailMode r true (2*u)*tailMoment true 15 N U) := by
  have h0:=triple_mode_tail (K:=15) (N:=N) r hr false hu hU
  have h1:=triple_mode_tail (K:=15) (N:=N) r hr true hu hU

  have hβ :=hr.1.2.2.1
  have hb:=c.bpos
  have hmain:=mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h0 (show 0≤√σ*exp (-a/2) by positivity))
    (mul_le_mul_of_nonneg_left h1 (show 0≤√r.beta*exp ((c.b-2*c.Y-a)/2) by positivity))) (show 0≤3*c.b/2 by positivity)
  convert hmain using 1
  · unfold middleDeltaBound splitMajor tailMode
    simp only [ite_false,ite_true,Bool.false_eq_true,div_one,mul_add,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro g hg
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    ring
  · ring

end
end Second.Frames





