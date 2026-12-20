import Second.Early.LowAblationSelected

namespace Second.Early.LowAblation
open Finset SignedReflection.Reciprocal.Micro

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def pairWeight (k i j : ℕ) : ℕ :=
  raw (152+i)*raw (303+j)*lane32 w24 (146-i-j-k)

theorem qNodup : qIndices.Nodup := by decide +kernel
theorem rNodup : rIndices.Nodup := by decide +kernel
theorem sNodup : sIndices.Nodup := by decide +kernel
theorem qSubset : qIndices.toFinset ⊆ range 144 := by decide +kernel
theorem rSubset : rIndices.toFinset ⊆ range 146 := by decide +kernel
theorem sSubset : sIndices.toFinset ⊆ range 146 := by decide +kernel

theorem pairCost_sum (k : ℕ) :
    pairCost k = ∑ i∈qIndices.toFinset,∑ j∈rIndices.toFinset,pairWeight k i j := by
  unfold pairCost pairWeight
  rw [qEntries_read,rEntries_read]
  simp only [List.map_map,Function.comp_apply]
  simp only [←List.sum_toFinset _ rNodup,←List.sum_toFinset _ qNodup]
  rfl

def fullPair (k : ℕ) : ℕ :=
  ∑ i∈range 144,∑ j∈range 146,pairWeight k i j

theorem pairCost_le (k : ℕ) : pairCost k≤fullPair k := by
  rw [pairCost_sum,fullPair]
  calc
    _ ≤ ∑ i∈qIndices.toFinset,∑ j∈range 146,pairWeight k i j :=
      sum_le_sum fun i _=>sum_le_sum_of_subset rSubset
    _ ≤ _ := sum_le_sum_of_subset qSubset

def rawConvolution (q r s w : ℕ→ℕ) (n m b l : ℕ) : ℕ :=
  ∑ k∈range b,s k*(∑ i∈range n,∑ j∈range m,q i*r j*w (l-i-j-k))

def fullPay : ℕ :=
  rawConvolution (fun i=>raw (152+i)) (fun j=>raw (303+j))
    (fun k=>absoluteBin (303+k)) (lane32 w24) 144 146 146 146

theorem partialPay_sum : partialPay=∑ k∈sIndices.toFinset,absoluteBin (303+k)*pairCost k := by
  rw [partialPay,sEntries_read,List.map_map]
  exact (List.sum_toFinset _ sNodup).symm

theorem partialPay_le : partialPay≤fullPay := by
  rw [partialPay_sum]
  change _≤∑ k∈range 146,absoluteBin (303+k)*fullPair k
  calc
    _ ≤ ∑ k∈sIndices.toFinset,absoluteBin (303+k)*fullPair k :=
      sum_le_sum fun k _=>Nat.mul_le_mul_left _ (pairCost_le k)
    _ ≤ _ := sum_le_sum_of_subset sSubset

end Second.Early.LowAblation
