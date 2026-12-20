import Second.Flow.PackedMonotone
import Second.Flow.StreamCertificate

namespace Second.Flow.Compact
open Finset Second.Early SpectralChen.Lanes
open scoped Classical

lemma lane_shift_word (x s j : ℕ) : lane (x*B^s) j = if s ≤ j then lane x (j-s) else 0 := by
  by_cases h : s ≤ j
  · rw [if_pos h]
    have he : j=s+(j-s) := by omega
    conv_lhs => rw [lane,he,Nat.pow_add,Nat.mul_comm x (B^s),Nat.mul_div_mul_left _ _ (bn s)]
    rfl
  · rw [if_neg h]
    have he : s=j+(s-j) := by omega
    unfold lane
    rw [he,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm x (B^j),Nat.mul_assoc,Nat.mul_div_cancel_left _ (bn j)]
    have hp : 0 < s-j := by omega
    have hdiv : B ∣ B^(s-j) := dvd_pow_self B hp.ne'
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv _)

lemma lane_sum_bounded {ι : Type*} (s : Finset ι) (F : ι→ℕ) (j : ℕ)
    (h : ∀ i ≤ j,(∑ q∈s,lane (F q) i) < B) :
    lane (∑ q∈s,F q) j=∑ q∈s,lane (F q) j := by
  induction s using Finset.induction_on generalizing j with
  | empty=>simp [lane]
  | insert q s hq ih=>
    have htail : ∀ i ≤ j,(∑ p∈s,lane (F p) i) < B := by
      intro i hi
      have ht:=h i hi
      rw [sum_insert hq] at ht
      omega
    rw [sum_insert hq,sum_insert hq]
    have hs : ∀ i < j+1,lane (F q) i+lane (∑ p∈s,F p) i < B := by
      intro i hi
      rw [ih i (fun k hk=>htail k (by omega))]
      have ht:=h i (by omega)
      rwa [sum_insert hq] at ht
    rw [lane_add (by omega : j < j+1) hs,ih j htail]

def dotPriceWord (P : BlockGrid) (n : ℕ) : ℕ := P.up.total+fill n S

lemma dotPriceWord_read {P : BlockGrid} {n i : ℕ} (hp : P.fit n) (hi : i < n) :
    lane (dotPriceWord P n) i=S+(P.read false i).total := by
  have hbound : ∀ j < n,(P.read false j).total < 2*lim := by
    intro j hj
    exact (Nat.add_lt_add (hp.1.1 j hj) (hp.1.2 j hj)).trans_eq (by omega)
  have hsum : ∀ j < n,lane P.up.total j+lane (fill n S) j < B := by
    intro j hj
    rw [Pack.total_read (Pack.fit_wide hp.1) hj,lane_fill hj (by decide)]
    have h:=hbound j hj
    change (P.read false j).total+S < B
    exact (Nat.add_lt_add_right h S).trans (by decide)
  unfold dotPriceWord
  rw [lane_add hi hsum,Pack.total_read (Pack.fit_wide hp.1) hi,lane_fill hi (by decide)]
  exact Nat.add_comm _ _

lemma dotPriceWord_bound {P : BlockGrid} {n i : ℕ} (hp : P.fit n) (hi : i < n) :
    lane (dotPriceWord P n) i ≤ 4*lim := by
  rw [dotPriceWord_read hp hi]
  have h1:=hp.1.1 i hi
  have h2:=hp.1.2 i hi
  change S+((P.up.read i).c0+(P.up.read i).c1) ≤ 4*lim
  change (P.up.read i).c0 < lim at h1
  change (P.up.read i).c1 < lim at h2
  have hS : S ≤ lim:=by decide
  omega

def tagWeight (K e q : ℕ) : ℕ := SpectralChen.Intervals.Rows.Ordered.Grid.tick K q+
  (if q=e then SpectralChen.Intervals.Rows.Ordered.Grid.extra K e else 0)

def tagMass (K z e : ℕ) : ℕ := ∑ q∈Ioc z e,tagWeight K e q

def tagMassWord (K k i z e : ℕ) : ℕ :=
  ∑ q∈Ioc z e,tagWeight K e q*B^(i*k/K-(i-q)*k/K)

lemma packedTagNum_sum (P : BlockGrid) (K k i z e : ℕ) (he : z < e) :
    packedTagNum P K k i z e =∑ q∈Ioc z e,tagWeight K e q*(S+packedPriceAt P K k false (i-q)) := by
  unfold packedTagNum tagWeight
  simp only [Nat.add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq',if_pos (mem_Ioc.mpr ⟨he,le_rfl⟩)]

/-- A dot product of the exact weighted price coefficients is one lane
of the corresponding integer product. The total weight bound prevents
all carries in the inspected lower lanes. -/
theorem packedTagNum_dot (P : BlockGrid) {n K k i z e : ℕ} (hp : P.fit n)
    (hi : i*k/K < n) (he : z < e) (hm : tagMass K z e ≤ 4*S) :
    packedTagNum P K k i z e=lane (dotPriceWord P n*tagMassWord K k i z e) (i*k/K) := by
  let top := i*k/K
  let X := dotPriceWord P n
  let s := Ioc z e
  let shift := fun q : ℕ=>top-(i-q)*k/K
  let weight := tagWeight K e
  have hw : ∀ q∈s,weight q ≤ 4*S := fun q hq=>(single_le_sum (fun q _=>Nat.zero_le (weight q)) hq).trans hm
  have hcap : ∀ j ≤ top,lane X j ≤ 4*lim := fun j hj=>dotPriceWord_bound hp (hj.trans_lt hi)
  have hmul : ∀ q∈s, ∀ j ≤ top,lane X j*weight q < B := by
    intro q hq j hj
    exact (Nat.mul_le_mul (hcap j hj) (hw q hq)).trans_lt (by decide)
  have hterm : ∀ q∈s,∀ j ≤ top,
      lane (X*(weight q*B^(shift q))) j = if shift q ≤ j then lane X (j-shift q)*weight q else 0 := by
    intro q hq j hj
    rw [←Nat.mul_assoc,lane_shift_word]
    split
    next hs => rw [lane_mul (by omega : j-shift q < top+1) (fun l hl=>hmul q hq l (by omega))]
    next=>rfl
  have hsum : ∀ j ≤ top,(∑ q∈s,lane (X*(weight q*B^(shift q))) j) < B := by
    intro j hj
    calc
      _  ≤  ∑ q∈s,(4*lim)*weight q := by
        apply sum_le_sum
        intro q hq
        rw [hterm q hq j hj]; split
        · exact Nat.mul_le_mul_right _ (hcap _ (by omega))
        · exact Nat.zero_le _
      _ = (4*lim)*tagMass K z e := by unfold tagMass; rw [mul_sum]
      _  ≤  (4*lim)*(4*S) := Nat.mul_le_mul_left _ hm
      _ < B := by decide
  rw [packedTagNum_sum P K k i z e he]
  change (∑ q∈s,weight q*(S+packedPriceAt P K k false (i-q)))=lane (X*(∑ q∈s,weight q*B^shift q)) top
  rw [mul_sum,lane_sum_bounded s _ top hsum]
  apply sum_congr rfl
  intro q hq
  have hidx : (i-q)*k/K ≤ top := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hshift : shift q ≤ top := Nat.sub_le _ _
  rw [hterm q hq top le_rfl,if_pos hshift,show top-shift q=(i-q)*k/K from Nat.sub_sub_self hidx]
  rw [dotPriceWord_read hp (hidx.trans_lt hi)]
  exact Nat.mul_comm _ _

lemma tagWord_le (P : BlockGrid) {n K k i z e upper W : ℕ} (hp : P.fit n)
    (hi : i*k/K < n) (he : z < e) (hm : tagMass K z e ≤ 4*S) (hW : tagMassWord K k i z e=W)
    (h : lane (dotPriceWord P n*W) (i*k/K) ≤ upper) : packedTagNum P K k i z e ≤ upper := by
  rwa [packedTagNum_dot P hp hi he hm,hW]

end Second.Flow.Compact



