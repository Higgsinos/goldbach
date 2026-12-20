import Second.Frames.MiddleRemoval
import Second.Frames.TraceCancellation
import Second.Early.InactiveCredit

/-! The true omitted-prime correction is attached to the same z< q≤ y
band as the ordinary mark credit. The factor is charged only once. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows

def middleDivisors (N : ℕ) : Finset ℕ := N.primeFactors.filter (fun p=>5< p)

def middleTail (N : ℕ) (z : ℝ) (U : ℕ) : Finset ℕ := (middleDivisors N).filter (fun p=>z<(p:ℝ) ∧ p≤ U)

def divisorLoss (N : ℕ) : ℝ := ∏ p∈middleDivisors N,((p:ℝ)-1)/((p:ℝ)-2)

def tailLoss (N : ℕ) (z : ℝ) (U : ℕ) : ℝ := ∏ p∈middleTail N z U,((p:ℝ)-1)/((p:ℝ)-2)

theorem middleDivisors_prime {N p : ℕ} (hp : p∈middleDivisors N) : p.Prime ∧ 5< p :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem middleDivisors_dvd {N p : ℕ} (hp : p∈middleDivisors N) : p∣N := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1

theorem vlocal_pos {p : ℕ} (hp : 3≤ p) : 0< vlocal p := by
  unfold vlocal
  have hh : (3:ℝ)≤ p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem removedProduct_pos {P : Finset ℕ} (hP : ∀ p∈P,3≤ p) : 0< removedProduct P :=
  prod_pos fun p hp=>vlocal_pos (hP p hp)

theorem removedProduct_inv {P : Finset ℕ} (hP : ∀ p∈P,3≤ p) :
    (removedProduct P)⁻¹=∏ p∈P,((p:ℝ)-1)/((p:ℝ)-2) := by
  unfold removedProduct
  rw [←prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hh : (3:ℝ)≤ p := by exact_mod_cast hP p hp
  have he : vlocal p=((p:ℝ)-2)/((p:ℝ)-1) := by unfold vlocal; field_simp [show (p:ℝ)-1≠0 by linarith] <;> ring
  rw [he,inv_div]

theorem labels_only_middle {N U : ℕ} (hN : 0< N) :
    labels 15 N U=labels 15 (∏ p∈middleDivisors N,p) U := by
  ext d
  simp only [labels,mem_filter,mem_powerset,eligible,subset_iff,mem_filter,mem_range]
  refine and_congr_left (fun h=>?_)
  constructor
  · intro hh p hp
    obtain ⟨hmem,hpr,h3,hnd⟩:=hh hp
    have hdiv : (∏ q∈middleDivisors N,q)∣N :=
      (prod_dvd_prod_of_subset _ _ (fun q=>q) (filter_subset _ _)).trans N.prod_primeFactors_dvd
    exact ⟨hmem,hpr,h3,fun hd=>hnd (hd.trans (Nat.mul_dvd_mul_left _ hdiv))⟩
  · intro hh p hp
    obtain ⟨hmem,hpr,h3,hnd⟩:=hh hp
    refine ⟨hmem,hpr,h3,?_⟩
    intro hd
    rcases hpr.dvd_mul.mp hd with h15|hN'
    · exact hnd (dvd_mul_of_dvd_left h15 _)
    · have hp5 : 5< p := by
        by_contra! h
        have h4 : p≠4 := by intro he; exact (by decide : ¬Nat.Prime 4) (he ▸ hpr)
        have hh : p=3∨p=5 := by omega
        exact hh.elim (fun e=>hnd (dvd_mul_of_dvd_left (e ▸ (by decide : 3∣15)) _))
          (fun e=>hnd (dvd_mul_of_dvd_left (e ▸ (by decide : 5∣15)) _))
      have hm : p∈middleDivisors N := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hN',hN.ne'⟩,hp5⟩
      exact hnd (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hm) _)

theorem column_divisors_lower {N U : ℕ} (hN : 0< N) :
    columnMass (labels 15 1 U) colH/divisorLoss N ≤ columnMass (labels 15 N U) colH := by
  let P:=middleDivisors N
  have hP : ∀ p∈P,p.Prime ∧ 3≤ p := fun p hp=>⟨(middleDivisors_prime hp).1,by have hh:=(middleDivisors_prime hp).2; omega⟩
  have h:=column_remove_product (K:=15) (U:=U) P hP 1
  have hpos:=removedProduct_pos (fun p hp=>(hP p hp).2)
  rw [one_mul,←labels_only_middle hN] at h
  unfold divisorLoss
  rw [←removedProduct_inv (fun p hp=>(hP p hp).2)]
  simpa [div_inv_eq_mul] using h

def smallMiddle (N : ℕ) (z : ℝ) : Finset ℕ := (middleDivisors N).filter (fun p=>(p:ℝ)≤ z)

theorem middle_alpha_normalization (N : ℕ) (hN : 0< N) {z : ℝ} (hz : 5≤ z) :
    V 1 z*baseAlpha halfBase N=(3/8)*V N z*removedProduct (smallMiddle N z) := by
  let P:=primeSet z
  have hmask := baseAlpha_reindex N hz
  have hBase : ((∏ p∈P,if p∈halfBase then vlocal p else 1):ℝ)=3/8 := by
    have hh : P.filter (fun p=>p∈halfBase)=halfBase := by ext p; simp only [mem_filter]; exact ⟨And.right,fun hp=>⟨halfBase_subset z hz hp,hp⟩⟩
    rw [←prod_filter,hh]
    norm_num [halfBase,vlocal]
  have hS : P.filter (fun p=>5< p ∧ p∣N)=smallMiddle N z := by
    ext p
    simp only [P,primeSet,smallMiddle,middleDivisors,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨hp,hpr⟩,hp5,hd⟩
      exact ⟨⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hN.ne'⟩,hp5⟩,(Nat.le_floor_iff (by linarith : 0≤z)).mp (Nat.le_of_lt_succ hp)⟩
    · rintro ⟨⟨hp,hp5⟩,hz'⟩
      obtain ⟨hpr,hd,_⟩:=Nat.mem_primeFactors.mp hp
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hz'),hpr⟩,hp5,hd⟩
  rw [V_reindex,V_reindex,hmask,←hBase,←hS,removedProduct,prod_filter,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpr :=(mem_filter.mp hp).2
  have hp2:=hpr.two_le
  by_cases hb : p∈halfBase
  · have hh : p=3∨p=5 := by simpa [halfBase] using hb
    have h3 : 3≤ p := by omega
    have hp5 : ¬5< p := by omega
    by_cases hn:p∣N <;> simp [hb,hn,h3,hp5,hpr.ne_one]
  · by_cases h3 : 3≤ p
    · have hp5 : 5< p := by
        by_contra! h
        have h4 : p≠4 := by intro he; exact (by decide : ¬Nat.Prime 4) (he ▸ hpr)
        have hh : p=3∨p=5 := by omega
        exact hb (by simpa [halfBase] using hh)
      by_cases hn:p∣N <;> simp [hb,hn,h3,hp5,hpr.ne_one]
    · have hp5 : ¬5< p := by omega
      simp [hb,h3,hp5]

def columnDivisors (N U : ℕ) := (middleDivisors N).filter (fun p=>p≤U)

theorem labels_only_columnDivisors {N U : ℕ} (hN : 0<N) :
    labels 15 N U=labels 15 (∏ p∈columnDivisors N U,p) U := by
  rw [labels_only_middle hN]
  ext d
  simp only [labels,mem_filter,mem_powerset,eligible,subset_iff,mem_filter,mem_range]
  refine and_congr_left (fun _=>?_)
  constructor
  · intro hh p hp
    obtain ⟨hmem,hpr,h3,hnd⟩:=hh hp
    have hdiv : (∏ q∈columnDivisors N U,q)∣∏ q∈middleDivisors N,q :=
      prod_dvd_prod_of_subset _ _ (fun q=>q) (filter_subset _ _)
    exact ⟨hmem,hpr,h3,fun hd=>hnd (hd.trans (Nat.mul_dvd_mul_left _ hdiv))⟩
  · intro hh p hp
    obtain ⟨hmem,hpr,h3,hnd⟩:=hh hp
    refine ⟨hmem,hpr,h3,?_⟩
    intro hd
    rcases hpr.dvd_mul.mp hd with h15|hrest
    · exact hnd (dvd_mul_of_dvd_left h15 _)
    · obtain ⟨q,hq,hpq⟩:=(hpr.prime.dvd_finsetProd_iff (fun q : ℕ=>q)).mp hrest
      have hqpr:=(middleDivisors_prime hq).1
      have he:=(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
      subst q
      have hmem' : p∈columnDivisors N U := mem_filter.mpr ⟨hq,by omega⟩
      exact hnd (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hmem') _)

theorem column_divisors_restricted_lower {N U : ℕ} (hN : 0<N) :
    columnMass (labels 15 1 U) colH*removedProduct (columnDivisors N U)≤columnMass (labels 15 N U) colH := by
  let P:=columnDivisors N U
  have hP : ∀ p∈P,p.Prime ∧ 3≤p := by
    intro p hp
    have h:=middleDivisors_prime (mem_filter.mp hp).1
    exact ⟨h.1,by omega⟩
  have h:=column_remove_product (K:=15) (U:=U) P hP 1
  rw [one_mul,←labels_only_columnDivisors hN] at h
  exact h

theorem removedProduct_le_of_subset {P R : Finset ℕ} (h : P⊆R) (hR : ∀ p∈R,3≤p) :
    removedProduct R≤removedProduct P := by
  have hdis : Disjoint P (R\P) := disjoint_left.mpr (fun p hp hnot=>(mem_sdiff.mp hnot).2 hp)
  have he : P∪(R\P)=R := by ext p; simp only [mem_union,mem_sdiff]; exact ⟨fun h'=>h'.elim (fun hp=>h hp) And.left,fun h'=>by by_cases hp:p∈P; exact Or.inl hp; exact Or.inr ⟨h',hp⟩⟩
  unfold removedProduct
  rw [←he,prod_union hdis]
  apply mul_le_of_le_one_right (prod_nonneg fun p hp=>(vlocal_pos (hR p (h hp))).le)
  apply prod_le_one₀
  · intro p hp
    exact (vlocal_pos (hR p (mem_sdiff.mp hp).1)).le
  · intro p hp
    have hh : (3:ℝ)≤p := by exact_mod_cast hR p (mem_sdiff.mp hp).1
    unfold vlocal
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

theorem middle_trace_ratio {N U : ℕ} (hN : 0<N) {z v G₀ : ℝ} (hz : 5≤z)
    (hv : 0<v) (hv' : v≤V 1 z) (hG₀ : 0<G₀) (hG₀' : G₀≤columnMass (labels 15 1 U) colH) :
    baseAlpha halfBase N/(V N z*columnMass (labels 15 N U) colH)≤
      3/(8*v*G₀)*tailLoss N z U := by
  let P:=columnDivisors N U
  let S:=P.filter (fun p : ℕ=>(p:ℝ)≤z)
  let T:=middleTail N z U
  let G:=columnMass (labels 15 N U) colH
  let α:=baseAlpha halfBase N
  have hP : ∀ p∈P,3≤p := by intro p hp; have h:=(middleDivisors_prime (mem_filter.mp hp).1).2; omega
  have hS : S⊆smallMiddle N z := by
    intro p hp
    obtain ⟨h1,h2⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  have hT : P.filter (fun p : ℕ=>¬(p:ℝ)≤z)=T := by
    ext p
    simp only [P,T,columnDivisors,middleTail,mem_filter,not_le]
    tauto
  have hsplit : removedProduct P=removedProduct S*removedProduct T := by
    unfold removedProduct
    rw [←hT]
    exact (prod_filter_mul_prod_filter_not P (fun p : ℕ=>(p:ℝ)≤z) vlocal).symm
  have hSsmall : removedProduct (smallMiddle N z)≤removedProduct S :=
    removedProduct_le_of_subset hS (fun p hp=>by have h:=(middleDivisors_prime (mem_filter.mp hp).1).2; omega)
  have hTpos : 0<removedProduct T := removedProduct_pos (fun p hp=>by rw [←hT] at hp; exact hP p (mem_filter.mp hp).1)
  have hsmallpos : 0<removedProduct (smallMiddle N z) := removedProduct_pos (fun p hp=>by have h:=(middleDivisors_prime (mem_filter.mp hp).1).2; omega)
  have hG : G₀*removedProduct (smallMiddle N z)*removedProduct T≤G := by
    calc
      _ ≤ G₀*removedProduct S*removedProduct T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSsmall hG₀.le) hTpos.le
      _ = G₀*removedProduct P := by rw [hsplit]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hG₀' (removedProduct_pos hP).le).trans (column_divisors_restricted_lower hN)
  have hGpos := (mul_pos (mul_pos hG₀ hsmallpos) hTpos).trans_le hG
  have hα := middle_alpha_normalization N hN hz
  have hV := V_pos N z
  have hV1 :=V_pos 1 z
  have hαpos :=halfAlpha_pos N
  have htail : tailLoss N z U=1/removedProduct T := by
    unfold tailLoss
    rw [one_div,removedProduct_inv (P:=T) (fun p hp=>by rw [←hT] at hp; exact hP p (mem_filter.mp hp).1)]
  rw [htail]
  change α/(V N z*G)≤_
  calc
    _ = 3/(8*V 1 z)*(removedProduct (smallMiddle N z)/G) := by
      field_simp [hV.ne',hV1.ne',hGpos.ne']
      dsimp [α] at *
      nlinarith only [hα]
    _ ≤ 3/(8*v)*(removedProduct (smallMiddle N z)/(G₀*removedProduct (smallMiddle N z)*removedProduct T)) := by
      have h1 : 3/(8*V 1 z)≤3/(8*v) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2:=div_le_div_of_nonneg_left hsmallpos.le (mul_pos (mul_pos hG₀ hsmallpos) hTpos) hG
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by field_simp [hv.ne',hG₀.ne',hTpos.ne',hsmallpos.ne'] <;> ring

theorem removedProduct_additive {P : Finset ℕ} (hP : ∀ p∈P,3≤p) :
    1-(∑ p∈P,1/((p:ℝ)-1))≤removedProduct P := by
  induction P using Finset.induction_on with
  | empty => simp [removedProduct]
  | @insert p S hp ih =>
    have h2 := hP p (mem_insert_self p S)
    have hS : ∀ q∈S,3≤q := fun q hq=>hP q (mem_insert_of_mem hq)
    have hnon:= (vlocal_pos h2).le
    have hsum : 0≤∑ q∈S,1/((q:ℝ)-1) := by
      apply sum_nonneg
      intro q hq
      have h : (3:ℝ)≤q := by exact_mod_cast hS q hq
      exact div_nonneg zero_le_one (by linarith)
    have hp' : 0≤1/((p:ℝ)-1) := by
      have h : (3:ℝ)≤p := by exact_mod_cast h2
      exact div_nonneg zero_le_one (by linarith)
    have h :=mul_le_mul_of_nonneg_left (ih hS) hnon
    unfold removedProduct vlocal at h ⊢
    rw [sum_insert hp,prod_insert hp]
    nlinarith only [h,mul_nonneg hp' hsum]

theorem tailLoss_le_credit {N U : ℕ} (hN : 0< N) {Z Y : ℝ} (hZ : 0< Z) (hUY : (U:ℝ)≤ exp Y)
    (hd : Second.Early.inactiveMark N Z Y<1) :
    tailLoss N (exp Z) U≤1/(1-Second.Early.inactiveMark N Z Y) := by
  let P:=middleTail N (exp Z) U
  have hP (p : ℕ) (hp : p∈P) : 3≤ p := by have h:=(middleDivisors_prime (mem_filter.mp hp).1).2; omega
  have hsub : P⊆Second.Early.inactiveBand N Z Y := by
    intro p hp
    obtain ⟨h1,h2⟩:=mem_filter.mp hp
    have hpr :=(middleDivisors_prime h1).1
    have hdvd:=middleDivisors_dvd h1
    have hp0 : (0:ℝ)< p := by exact_mod_cast hpr.pos
    unfold Second.Early.inactiveBand
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hN hdvd)),hpr,hdvd,?_,?_⟩
    · exact (lt_log_iff_exp_lt hp0).mpr h2.1
    · exact (log_le_iff_le_exp hp0).mpr ((by exact_mod_cast h2.2 : (p:ℝ)≤ U).trans hUY)
  have hsum : (∑ p∈P,1/((p:ℝ)-1))≤ Second.Early.inactiveMark N Z Y := by
    unfold Second.Early.inactiveMark
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>by
      have hh:=(mem_filter.mp hp).2.1.two_le
      have h':(2:ℝ)≤ p:=by exact_mod_cast hh
      exact div_nonneg zero_le_one (by linarith))
  have hpr:=removedProduct_additive hP
  have h : 0<1-Second.Early.inactiveMark N Z Y := sub_pos.mpr hd
  have hprod:=removedProduct_pos hP
  unfold tailLoss
  rw [←removedProduct_inv hP,←one_div]
  exact div_le_div_of_nonneg_left zero_le_one h (by linarith only [hsum,hpr])

end
end Second.Frames





