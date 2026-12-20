import Second.Flow.CommonTickWord

namespace Second.Flow.Compact
open Finset Second.Early SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open scoped Classical

/-- The global tick bound is much smaller than the carry-free lane
capacity. This wider version may be reused for every subinterval of one
checked common weight table. -/
theorem packedTagNum_dot_wide (P : BlockGrid) {n K k i z e : ℕ} (hp : P.fit n)
    (hi : i*k/K < n) (he : z < e) (hm : tagMass K z e ≤ 16*S) :
    packedTagNum P K k i z e=lane (dotPriceWord P n*tagMassWord K k i z e) (i*k/K) := by
  let top := i*k/K
  let X := dotPriceWord P n
  let s := Ioc z e
  let shift := fun q : ℕ=>top-(i-q)*k/K
  let weight := tagWeight K e
  have hw : ∀ q∈s,weight q ≤ 16*S := fun q hq=>(single_le_sum (fun q _=>Nat.zero_le (weight q)) hq).trans hm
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
      _  ≤  (4*lim)*(16*S) := Nat.mul_le_mul_left _ hm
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

lemma tagWord_le_wide (P : BlockGrid) {n K k i z e upper W : ℕ} (hp : P.fit n)
    (hi : i*k/K < n) (he : z < e) (hm : tagMass K z e ≤ 16*S) (hW : tagMassWord K k i z e=W)
    (h : lane (dotPriceWord P n*W) (i*k/K) ≤ upper) : packedTagNum P K k i z e ≤ upper := by
  rwa [packedTagNum_dot_wide P hp hi he hm,hW]


/-- The total mass of one requested interval is bounded by the same
coarse global native tick mass and its single terminal extra. -/
lemma tagMass_le_common {K z e n : ℕ} (he : z<e) (hen : e≤n)
    (hT : tickTotal K n≤8*S) (hx : extra K e≤S) : tagMass K z e≤16*S := by
  unfold tagMass tagWeight
  simp only [sum_add_distrib]
  rw [sum_ite_eq',if_pos (mem_Ioc.mpr ⟨he,le_rfl⟩)]
  have hsub : (∑ q∈Ioc z e,tick K q)≤tickTotal K n := by
    unfold tickTotal
    exact sum_le_sum_of_subset (fun q hq=>mem_Ioc.mpr ⟨(Nat.zero_le z).trans_lt (mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2.trans hen⟩)
  have ht := hsub.trans hT
  omega

end Second.Flow.Compact
