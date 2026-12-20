import Second.Flow.PriceTable
import Second.Flow.AtomTable
import Second.Flow.SlotPrice
import SpectralChen.Reflection.GlobalOrderedBinCost

namespace Second.Flow.Compact

open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)

abbrev S := priceScale
abbrev T := expPrecision
abbrev E := expUnit

def headPrimes : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]
def headJumps : List Nat := [36,52,63,77,83,91,95,101,108,110,116,119,121,124,128,131,132,135,137,138,140,142,144,147,148,149,150,151,152]
def headGates : List Nat := [0,36,87,149,226,308,399,493]

def cap : AffineNat := ⟨ceilNat (10005*S) 10000,0⟩

def fastRate (k : Nat) : Nat := ceilNat (E*T) (expLower 1 k)

def fastVal (k : Nat) : Nat → Nat
  | 0 => E
  | i+1 => ceilNat (fastRate k*fastVal k i) E

def fastArray (k : Nat) : Nat → Array Nat
  | 0 => #[]
  | i+1 =>
    let a := fastArray k i
    a.push (if i=0 then E else ceilNat (fastRate k*(a[i-1]?.getD E)) E)

def sourceTop (H k nu i : Nat) : Nat := 601*193*64*k+50000*((H*k-2*i)*32+(headGates[nu]?.getD 0)*k)

def sourcePrice (H k nu i fast : Nat) : AffineNat :=
  ⟨0,ceilNat (6*1000010*2^nu*S*sourceTop H k nu i*fast) (10^6*193000*64*k*E)⟩

def applySource (H k nu : Nat) (fast : Array Nat) (P : PriceTable) : PriceTable :=
  insertSource P (ceilNat (k*(headGates[nu]?.getD 0)) 32) (fun i => sourcePrice H k nu i (fast[i]?.getD 0))

def headStep (H k : Nat) (fast : Array Nat) (P : PriceTable) (i : Nat) : PriceTable :=
  let p := headPrimes[i]?.getD 3
  let j := ceilNat (k*(headJumps[i]?.getD 0)) 32
  let Q := singletonArray P j (singletonMass p) (singletonAttenuation p j k) cap
  if i+1≤7 then applySource H k (i+1) fast Q else Q

def initial (H k count : Nat) : PriceTable :=
  let n := H*k/2+1
  let fast := fastArray k n
  let P := Array.replicate n (⟨⟨2*H*S,0⟩,cap⟩ : PriceRow)
  let start := applySource H k 0 fast P
  (List.range count).foldl (headStep H k fast) start

/-- The exact attenuation integer for a full or terminal slot in (20)–(21). -/
def slotAttenuation (j0 k0 j k M : Nat) (terminal : Bool) : Nat :=
  let coarse := ceilNat (4989*S*T) (5000*expLower (j*k0-j0*k) (k*k0))
  let fine := ∑ l ∈ Finset.Ioc (max 153 ((j0-1)*(32/k0))) (j0*(32/k0)), Atoms.table l
  let W := 4989*S*fine + (5000-4989)*M*10^14
  let exact := ceilNat (S*T*W) (5000*M*10^14*expLower j k)
  min S (if j0≤13*k0 ∧ !terminal then min coarse exact else coarse)

def slotStep (k0 k : Nat) (P : PriceTable) (j0 M : Nat) (terminal : Bool) : PriceTable :=
  if M=0 then P else
    let j := ceilNat (j0*k) k0
    blockArray P j (alphaPrice M) (slotAttenuation j0 k0 j k M terminal) cap P.size

def regularStep (k0 k : Nat) (P : PriceTable) (j0 : Nat) : PriceTable := slotStep k0 k P j0 (tick k0 j0) false

def terminalStep (k0 k : Nat) (P : PriceTable) (j0 : Nat) : PriceTable := slotStep k0 k P j0 (extra k0 j0) true

def terminalProfile (H k0 k count endpoint : Nat) : PriceTable :=
  let P := initial H k count
  if count<29 then P else
    let Q := (List.range (endpoint-153*k0/32)).foldl (fun Q off => regularStep k0 k Q (153*k0/32+off+1)) P
    terminalStep k0 k Q endpoint

def priceAt (P : PriceTable) (k0 k : Nat) (b : Bool) (i : Nat) : Nat := (bestPrice P b (i*k/k0)).total

def tagNumerator (P : PriceTable) (k0 k i z endpoint : Nat) : Nat :=
  (∑ slot ∈ Finset.Ioc z endpoint, tick k0 slot*(S+priceAt P k0 k false (i-slot)))+
    extra k0 endpoint*(S+priceAt P k0 k false (i-endpoint))

end Second.Flow.Compact
