import Second.Early.FortyWordData

/-! The short reciprocal windows are read from the globally checked
radix words. The last comparison uses integer products only. -/
namespace Second.Early
open Finset SpectralChen.Lanes Second.Flow
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem ordMass45 {y : ℕ} (hy : y ≤ 644) : (∑ j∈Ioc 224 y,tick 32 j) ≤ 256*S := by
  have hc : (Ioc 224 y).card ≤ 645 := by
    have hs : Ioc 224 y ⊆ range 645 := fun q hq=>mem_range.mpr ((mem_Ioc.mp hq).2.trans_lt (by omega))
    exact (card_le_card hs).trans_eq (card_range _)
  calc
    _ ≤ ∑ j∈Ioc 224 y,S/8 := sum_le_sum fun j hj =>(ordWord45_at (by have := (mem_Ioc.mp hj).1; omega) ((mem_Ioc.mp hj).2.trans hy)).2
    _ = (Ioc 224 y).card*(S/8) := by simp [sum_const]
    _ ≤ 645*(S/8) := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by decide

theorem sqMass45 {J : ℕ} (hJ : J ≤ 416) : (∑ j∈Ioc 224 J,Short.squareFee j) ≤ 256*S := by
  have hc : (Ioc 224 J).card ≤ 417 := by
    have hs : Ioc 224 J ⊆ range 417 := fun q hq=>mem_range.mpr ((mem_Ioc.mp hq).2.trans_lt (by omega))
    exact (card_le_card hs).trans_eq (card_range _)
  calc
    _ ≤ ∑ j∈Ioc 224 J,S/8 := sum_le_sum fun j hj => (sqWord45_at (by have := (mem_Ioc.mp hj).1; omega) ((mem_Ioc.mp hj).2.trans hJ)).2.2
    _ = (Ioc 224 J).card*(S/8) := by simp [sum_const]
    _ ≤ 417*(S/8) := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by decide

theorem ordinarySlice45_eq {y : ℕ} (hy : 224 ≤ y) (hY : y ≤ 644) :
    weightSlice ordinaryWord45 224 y=ordinaryWeights45 y := by
  unfold ordinaryWeights45
  apply packed_weight_eq _ _ id _ y (256*S) (ordMass45 hY) (by decide)
  · exact fun q hq=>(mem_Ioc.mp hq).2
  · exact weightSlice_lt hy
  intro l hl
  rw [weightSlice_read hl]
  change (if 224<l then lane ordinaryWord45 l else 0)=∑ q∈Ioc 224 y,if l=q then tick 32 q else 0
  rw [sum_ite_eq]
  by_cases h : 224<l
  · rw [ite_eq_left h,ite_eq_left (mem_Ioc.mpr ⟨h,hl⟩)]
    exact (ordWord45_at (by omega) (hl.trans hY)).1
  · rw [ite_eq_right h,ite_eq_right (fun hh=>h (mem_Ioc.mp hh).1)]

theorem squareSlice45_eq {J : ℕ} (hJ : 224 ≤ J) (hJ' : J ≤ 416) :
    weightSlice squareWord45 448 (2*J)=squareWeights45 J := by
  unfold squareWeights45
  apply packed_weight_eq _ _ (fun q=>2*q) _ (2*J) (256*S) (sqMass45 hJ') (by decide)
  · intro q hq; exact Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2
  · exact weightSlice_lt (by omega)
  intro l hl
  rw [weightSlice_read hl]
  let t := l/2
  have ht : t ≤ J := by omega
  by_cases he : l=2*t
  · have hcong (q : ℕ) : l=2*q ↔ t=q := by omega
    simp_rw [hcong]
    rw [sum_ite_eq]
    by_cases h : 224<t
    · rw [ite_eq_left (by omega : 448<l),ite_eq_left (mem_Ioc.mpr ⟨h,ht⟩),he]
      exact (sqWord45_at (by omega) (ht.trans hJ')).1
    · rw [ite_eq_right (by omega : ¬448<l),ite_eq_right (fun hh=>h (mem_Ioc.mp hh).1)]
  · have hodd : l=2*t+1 := by omega
    have heq : (∑ q∈Ioc 224 J,if l=2*q then Short.squareFee q else 0)=0 := by
      apply sum_eq_zero
      intro q hq
      exact ite_eq_right (by omega : l≠2*q)
    rw [heq]
    split
    · rename_i h
      by_cases htlo : 225 ≤ t
      · rw [hodd]; exact (sqWord45_at htlo (ht.trans hJ')).2.1
      · have he : l=449 := by omega
        rw [he]
        decide +kernel
    · rfl

def checkFastRow45 (row : Row45) (u d W₁ W₂ : ℕ) : Bool :=
  let k := row.lo/8
  let X := priceWord03 u (k+1)
  let y := row.Y/4
  let J := min 416 (row.lo/16)
  let A := lane (X*W₁) k+lane (X*weightSlice ordinaryWord45 224 y) k+extra 32 y*(S+lane u (k-y))
  let Q := lane (X*W₂) k+lane (X*weightSlice squareWord45 448 (2*J)) k
  let den := 2*S*S
  let tailDen := 100*128*row.v
  let direct := 2*lane d k*S+A+2*Q
  decide (10000*(direct*tailDen*scale45+15*row.hi*row.tail*den*scale45+
    (2540000000+row.reflection)*den*tailDen)+23*den*tailDen*scale45<10000*den*tailDen*scale45)

theorem checkedFastRow45_of (row : Row45) (u d W₁ W₂ : ℕ)
    (hk : 448 ≤ row.lo/8) (hy : 224 ≤ row.Y/4) (hyk : row.Y/4 ≤ row.lo/8)
    (hY : row.Y/4 ≤ 644) (hJ : 224 ≤ min 416 (row.lo/16))
    (hI₁ : (∑ q∈(Short.light row.lastPrime).toFinset,Short.fee q false) ≤ 256*S)
    (hI₂ : (∑ q∈(Short.light row.lastPrime).toFinset,Short.fee q true) ≤ 256*S)
    (hu : ∀ i<row.lo/8+1,lane u i ≤ 2*lim)
    (hW₁ : initialWeights45 row.lastPrime false=W₁) (hW₂ : initialWeights45 row.lastPrime true=W₂)
    (h : checkFastRow45 row u d W₁ W₂=true) : checkActualRow45 row u d=true := by
  have hJ' : min 416 (row.lo/16) ≤ 416 := min_le_left _ _
  have hh := actualDot45_eq row u hk hy hyk hJ hI₁ hI₂ (ordMass45 hY) (sqMass45 hJ') hu hW₁ hW₂
    (ordinarySlice45_eq hy hY).symm (squareSlice45_eq hJ hJ').symm
  unfold checkActualRow45
  dsimp only
  rw [hh.1,hh.2]
  exact h

end Second.Early
