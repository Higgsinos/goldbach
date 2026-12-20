import Second.Frames.MiddleLog
import Second.Frames.ExpNegative
import Mathlib.Data.Rat.Floor

/-! Directed arithmetic for the complete second and fourth
conductor moments of the small Bessel frames. All numerical operations
are exact rational calculations with explicit upward root readings. -/
namespace Second.Early
open Second.Frames
open SpectralChen.Resolvent.Finite (prec lower)

abbrev shortScale : ℕ := 1000000000000

structure ShortBlock where
  k : ℕ
  wNum : ℕ
  wDen : ℕ
  conductors : List (ℕ×ℕ)
  deriving DecidableEq, Inhabited

def shortBlocks : Array ShortBlock := #[
  ⟨3,128,135,[(1,1),(3,1)]⟩,
  ⟨15,256,135,[(1,1),(3,1),(5,3),(15,3)]⟩,
  ⟨21,64,45,[(1,1),(3,1),(7,5),(21,5)]⟩,
  ⟨33,32,27,[(1,1),(3,1),(11,9),(33,9)]⟩,
  ⟨105,128,45,[(1,1),(3,1),(5,3),(15,3),(7,5),(21,5),(35,15),(105,15)]⟩,
  ⟨165,64,27,[(1,1),(3,1),(5,3),(15,3),(11,9),(33,9),(55,27),(165,27)]⟩,
  ⟨231,16,9,[(1,1),(3,1),(7,5),(21,5),(11,9),(33,9),(77,45),(231,45)]⟩,
  ⟨1155,32,9,[(1,1),(3,1),(5,3),(15,3),(7,5),(21,5),(35,15),(105,15),(11,9),(33,9),(55,27),(165,27),(77,45),(231,45),(385,135),(1155,135)]⟩]

def shortBlockAt (i : Fin 8) : ShortBlock := shortBlocks[i.val]!
def ShortBlock.weight (s : ShortBlock) : ℚ := (s.wNum:ℚ)/s.wDen

def shortEligible (X : ℕ) : List ℕ :=
  (List.range (X+1)).filter (fun p=> decide (11<p ∧ p.Prime))

def shortRootUp (x : ℚ) : ℚ := ((Nat.sqrt ⌊x*(shortScale:ℚ)^2⌋₊+1:ℕ):ℚ)/shortScale

def shortUp (x : ℚ) : ℚ := (⌈x*(shortScale:ℚ)⌉₊:ℚ)/shortScale

def shortLog (n : ℕ) : ℚ := (middleLog n:ℚ)/shortScale

def shortExpInv (a b : ℕ) : ℚ := (prec:ℚ)/lower a b

structure ShortBesselRow where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  W : ℕ
  U : ℕ
  m : ℕ
  sigma : ℕ
  beta : ℕ
  J : ℕ
  B : ℕ
  e2 : Array ℕ
  e4 : Array ℕ
  fee : ℕ
  rowFee : ℕ
  deriving DecidableEq, Inhabited

namespace ShortBesselRow

def a (r : ShortBesselRow) : ℚ := (r.lo:ℚ)/400
def b (r : ShortBesselRow) : ℚ := (r.hi:ℚ)/400
def Z (r : ShortBesselRow) : ℚ := (r.iz:ℚ)/16
def Y (r : ShortBesselRow) : ℚ := (r.iy:ℚ)/16
def M (r : ShortBesselRow) : ℚ := (r.m:ℚ)/2^52
def S (r : ShortBesselRow) : ℚ := (r.sigma:ℚ)/10^9
def T (r : ShortBesselRow) : ℚ := (r.beta:ℚ)/10^9
def C (r : ShortBesselRow) : ℚ := (r.B:ℚ)/10^9
def H (r : ShortBesselRow) : ℚ := (r.J:ℚ)/10^9
def R2 (r : ShortBesselRow) (i : Fin 8) : ℚ := (r.e2[i.val]?.getD 0:ℚ)/shortScale
def R4 (r : ShortBesselRow) (i : Fin 8) : ℚ := (r.e4[i.val]?.getD 0:ℚ)/shortScale

def mean (r : ShortBesselRow) (i : Fin 8) (power : ℕ) : ℚ :=
  let ls := (shortBlockAt i).conductors
  (ls.map (fun f=> (f.2:ℚ)*(r.C+r.H*shortLog f.1)^power)).sum / (ls.map Prod.snd).sum

def wave (r : ShortBesselRow) : ℚ := shortUp ((prec:ℚ)/Second.Frames.negLower (r.hi-50*r.iy) 400)

def costTerm (r : ShortBesselRow) (d : ℕ) (i : Fin 8) : ℚ :=
  let s := shortBlockAt i
  let x := r.H*shortLog d
  let q := (259*(r.R4 i+2*r.R2 i*x+x^2)+1296*r.H*(r.R2 i+x)+1884*r.H^2)/1000
  s.weight*shortRootUp (r.S+r.T*r.wave/(d*s.k))*q

def cost (r : ShortBesselRow) (d : ℕ) : ℚ :=
  shortUp ((List.finRange 8).map (r.costTerm d)).sum

def localFactor (p : ℕ) : ℚ := ((p:ℚ)-1)/((p:ℚ)-2)

def G (r : ShortBesselRow) : ℚ := 1+((shortEligible r.U).map (fun p=>1/((p:ℚ)-2))).sum

def base (r : ShortBesselRow) : ℚ := ((shortEligible r.W).map localFactor).prod

def energy (r : ShortBesselRow) : ℚ :=
  let ps := shortEligible r.U
  r.cost 1+3*(ps.map (fun p=>localFactor p*r.cost p)).sum+
    2*(ps.map (fun p=>((ps.filter (fun q=>q<p)).map (fun q=>localFactor p*localFactor q*r.cost (p*q))).sum)).sum

def alpha : ℚ := 1/2*3/4*5/6*9/10

def endpoint (r : ShortBesselRow) : ℚ := 6*r.b*r.W*shortExpInv r.lo 400*r.base/alpha

def price (r : ShortBesselRow) : ℚ :=
  r.base/r.G*(r.M+3*r.b/2*r.energy*shortExpInv r.lo 800)+1/10^7

def geometry (r : ShortBesselRow) : Prop :=
  11650≤r.lo ∧ r.lo<r.hi ∧ r.hi≤16950 ∧ 11<r.W ∧ r.W<221 ∧ 1≤r.U ∧ r.U≤r.W ∧
  (r.U=1 ∨ 11<r.U ∧ r.U.Prime) ∧ r.iz+1≤r.iy ∧ 50*r.iy≤r.hi ∧
  r.W*prec≤lower r.iz 16 ∧ prec<(r.W+1)*Second.Frames.negLower r.iz 16 ∧
  2310*r.W*r.W*prec≤lower r.lo 800 ∧ 0<lower r.lo 400 ∧ 0<lower r.lo 800 ∧
  0<Second.Frames.negLower (r.hi-50*r.iy) 400 ∧ 0<r.m ∧ 0<r.sigma ∧ 0<r.J ∧ 0<r.B

instance (r : ShortBesselRow) : Decidable r.geometry := by unfold geometry; infer_instance

def moments (r : ShortBesselRow) : Prop := ∀ i : Fin 8,
  shortRootUp (r.mean i 2)≤r.R2 i ∧ shortRootUp (r.mean i 4)≤r.R4 i ∧ (r.R2 i)^2≤r.R4 i

instance (r : ShortBesselRow) : Decidable r.moments := by unfold moments; infer_instance

def good (r : ShortBesselRow) : Prop := r.geometry ∧ r.moments ∧ r.endpoint≤1/10^7 ∧
    r.price≤(r.fee:ℚ)/shortScale ∧ r.fee≤100*r.rowFee

instance (r : ShortBesselRow) : Decidable r.good := by unfold good; infer_instance

end ShortBesselRow
end Second.Early


