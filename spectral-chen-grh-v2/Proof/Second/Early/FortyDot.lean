import Second.Early.FortyNumeric
import Second.Early.MicroDotPrice

/-! Carry-free products for the thirty-second logarithmic reciprocal
clock, preserving the original independent integer charges. -/
namespace Second.Early
open Finset SpectralChen.Lanes Second.Flow
open Second.Flow.Compact (lane_weighted_dot)
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem tallyNat45 (X k m : ℕ) :
    tally 32 X k 224 m=∑ j∈Ioc 224 (224+m),tick 32 j*(S+lane X (k-j)) := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [←Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right _ _)]
    simp only [tally,ih,fetch_lane,Nat.add_assoc]

theorem extraNat45 (X k m : ℕ) :
    Short.extraCost X k m=∑ j∈Ioc 224 (224+m),Short.squareFee j*(S+lane X (k-2*j)) := by
  induction m with
  | zero => simp [Short.extraCost]
  | succ m ih =>
    rw [←Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right _ _)]
    simp only [Short.extraCost,ih,fetch_lane,Nat.add_assoc]

theorem initialNat45 (b X k : ℕ) (sq : Bool) :
    Short.initialCost b X k sq=∑ q∈(Short.light b).toFinset,Short.fee q sq*(S+lane X (k-Short.jumpBy q sq)) := by
  unfold Short.initialCost
  have hd : (Short.light b).Nodup := Short.nodup.filter _
  rw [List.sum_toFinset _ hd]
  simp only [fetch_lane]

def initialWeights45 (b : ℕ) (sq : Bool) : ℕ :=
  ∑ q∈(Short.light b).toFinset,Short.fee q sq*B^(Short.jumpBy q sq)

def ordinaryWeights45 (y : ℕ) : ℕ := ∑ j∈Ioc 224 y,tick 32 j*B^j

def squareWeights45 (J : ℕ) : ℕ := ∑ j∈Ioc 224 J,Short.squareFee j*B^(2*j)

theorem initialDot45 (b X k : ℕ) (sq : Bool) (hk : 448 ≤ k)
    (hM : (∑ q∈(Short.light b).toFinset,Short.fee q sq) ≤ 256*S)
    (hu : ∀ i<k+1,lane X i ≤ 2*lim) :
    Short.initialCost b X k sq=lane (priceWord03 X (k+1)*initialWeights45 b sq) k := by
  rw [initialNat45,initialWeights45]
  rw [lane_weighted_dot _ _ (fun q=>Short.fee q sq) (fun q=>Short.jumpBy q sq) k (4*lim) (256*S)
    (fun j hj=>priceWord03_bound hu (by omega)) hM (by decide)]
  · apply sum_congr rfl
    intro q hq
    rw [priceWord03_read hu (by omega : k-Short.jumpBy q sq<k+1)]
  · intro q hq
    have h := (Short.scale (List.mem_toFinset.mp hq)).2.1
    cases sq <;> simp [Short.jumpBy] <;> omega

theorem ordinaryDot45 (X k y : ℕ) (hy : 224 ≤ y) (hyk : y ≤ k)
    (hMass : (∑ j∈Ioc 224 y,tick 32 j) ≤ 256*S) (hu : ∀ i<k+1,lane X i ≤ 2*lim) :
    charge 32 X k 224 y=lane (priceWord03 X (k+1)*ordinaryWeights45 y) k+extra 32 y*(S+lane X (k-y)) := by
  rw [charge,tallyNat45,Nat.add_sub_of_le hy,fetch_lane]
  unfold ordinaryWeights45
  change _=lane (priceWord03 X (k+1)*(∑ j∈Ioc 224 y,tick 32 j*B^(id j))) k+extra 32 y*(S+lane X (k-y))
  rw [lane_weighted_dot _ _ (tick 32) id k (4*lim) (256*S) (fun j hj=>priceWord03_bound hu (by omega)) hMass (by decide)]
  · congr 1
    apply sum_congr rfl
    intro q hq
    rw [priceWord03_read hu (by omega : k-id q<k+1)]
    rfl
  · intro q hq
    exact (mem_Ioc.mp hq).2.trans hyk

theorem squareDot45 (X k J : ℕ) (hJ : 224 ≤ J) (hJk : 2*J ≤ k)
    (hMass : (∑ j∈Ioc 224 J,Short.squareFee j) ≤ 256*S) (hu : ∀ i<k+1,lane X i ≤ 2*lim) :
    Short.extraCost X k (J-224)=lane (priceWord03 X (k+1)*squareWeights45 J) k := by
  rw [extraNat45,Nat.add_sub_of_le hJ]
  unfold squareWeights45
  rw [lane_weighted_dot _ _ Short.squareFee (fun j=>2*j) k (4*lim) (256*S)
    (fun j hj=>priceWord03_bound hu (by omega)) hMass (by decide)]
  · apply sum_congr rfl
    intro q hq
    rw [priceWord03_read hu (by omega : k-2*q<k+1)]
  · intro q hq
    exact (Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2).trans hJk

/-- These identities permit independent numeral witnesses for the three
static words. They retain all initial primes and both terminal bins. -/
theorem actualDot45_eq (row : Row45) (u : ℕ) {W₁ W₂ O Q : ℕ}
    (hk : 448 ≤ row.lo/8) (hy : 224 ≤ row.Y/4) (hyk : row.Y/4 ≤ row.lo/8)
    (hJ : 224 ≤ min 416 (row.lo/16))
    (hI₁ : (∑ q∈(Short.light row.lastPrime).toFinset,Short.fee q false) ≤ 256*S)
    (hI₂ : (∑ q∈(Short.light row.lastPrime).toFinset,Short.fee q true) ≤ 256*S)
    (hO : (∑ j∈Ioc 224 (row.Y/4),tick 32 j) ≤ 256*S)
    (hQ : (∑ j∈Ioc 224 (min 416 (row.lo/16)),Short.squareFee j) ≤ 256*S)
    (hu : ∀ i<row.lo/8+1,lane u i ≤ 2*lim)
    (hW₁ : initialWeights45 row.lastPrime false=W₁) (hW₂ : initialWeights45 row.lastPrime true=W₂)
    (hO' : ordinaryWeights45 (row.Y/4)=O) (hQ' : squareWeights45 (min 416 (row.lo/16))=Q) :
    let k := row.lo/8
    let X := priceWord03 u (k+1)
    Short.markedCost row.lastPrime u k (row.Y/4)=lane (X*W₁) k+lane (X*O) k+extra 32 (row.Y/4)*(S+lane u (k-row.Y/4)) ∧
      Short.squaredCost row.lastPrime u k (min 416 (row.lo/16))=lane (X*W₂) k+lane (X*Q) k := by
  dsimp only
  have hJk : 2*min 416 (row.lo/16) ≤ row.lo/8 := by omega
  constructor
  · unfold Short.markedCost
    rw [initialDot45 _ _ _ false hk hI₁ hu,ordinaryDot45 _ _ _ hy hyk hO hu,hW₁,hO']
    omega
  · unfold Short.squaredCost
    rw [initialDot45 _ _ _ true hk hI₂ hu,squareDot45 _ _ _ hJ hJk hQ hu,hW₂,hQ']

end Second.Early
