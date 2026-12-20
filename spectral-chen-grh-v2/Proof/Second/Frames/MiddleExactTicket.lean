import Second.Frames.MiddleCoeffRead
import Second.Frames.MiddlePrincipalFee
import Second.Frames.MiddleDivisorBudget

/-! Directed rational scalar prices for the exact-prefix middle cells.
All values are read from the same positive interval moments; the two
possible cases of the actual divisor 7 have separate loss factors. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Window.Fast (D)

structure ExactMiddleRow where
  lo : ℕ
  hi : ℕ
  iz : ℕ
  iy : ℕ
  oldmass : ℕ
  sigma : ℕ
  v : ℕ
  U : ℕ
  traceIndex : ℕ
  blockIndices : List QuotientIndices
  cut0 : ℕ
  next0 : ℕ
  cut1 : ℕ
  next1 : ℕ
  mass : ℕ
  fee : ℕ
  deriving DecidableEq

namespace ExactMiddleRow

def a (r : ExactMiddleRow) : ℚ := (r.lo:ℚ)/128
def b (r : ExactMiddleRow) : ℚ := (r.hi:ℚ)/128
def Z (r : ExactMiddleRow) : ℚ := (r.iz:ℚ)/128
def Y (r : ExactMiddleRow) : ℚ := (r.iy:ℚ)/128
def M (r : ExactMiddleRow) : ℚ := (r.mass:ℚ)/D
def S (r : ExactMiddleRow) : ℚ := (r.sigma:ℚ)/D
def V0 (r : ExactMiddleRow) : ℚ := (r.v:ℚ)/10^10
def E (a b : ℕ) : ℚ := (prec:ℚ)/lower a b

def band (r : ExactMiddleRow) : Fin 3 := if r.lo<56*128 then 0 else if r.lo<67*128 then 1 else 2

def rootUp (x : ℚ) : ℚ := ((Nat.sqrt ⌊x*(middleScale:ℚ)^2⌋₊+1:ℕ):ℚ)/middleScale

def G0 (r : ExactMiddleRow) (rs : Array PrefixTicket) : ℚ := ((PrefixTicket.readAt rs r.traceIndex).read 0:ℚ)/middleScale

def divisorRat (omit7 : Bool) (t : ℕ) : ℚ := ∏ p∈divisorCut omit7 t,((p:ℚ)-1)/((p:ℚ)-2)

def delta (r : ExactMiddleRow) (rs : Array PrefixTicket) (omit7 : Bool) : ℚ :=
  let blocks:=quotientIndices_read rs r.blockIndices
  let p0:=quotientModeMajor blocks false omit7 r.band
  let p1:=quotientModeMajor blocks true omit7 r.band
  let beta:=(middleConstantsRat r.band).2.1
  3*r.b/2*(rootUp r.S*E r.lo 256*p0+rootUp beta*E (r.lo+2*r.iy-r.hi) 256*p1)

def deltaLoss (r : ExactMiddleRow) (rs : Array PrefixTicket) : ℚ :=
  max (r.delta rs false*divisorRat true r.cut0) (r.delta rs true*divisorRat false r.cut1)

def gramFee (r : ExactMiddleRow) (rs : Array PrefixTicket) : ℚ := r.deltaLoss rs / r.G0 rs

def cutFactor (r : ExactMiddleRow) : ℚ := E r.iz 128/(1-E r.iz 128)

def T (r : ExactMiddleRow) (rs : Array PrefixTicket) : ℚ :=
  3*(r.M+r.gramFee rs)/(8*r.V0*r.G0 rs*(1-2*r.cutFactor*(1+r.gramFee rs/r.M)))

def endpoint (r : ExactMiddleRow) : ℚ := 6*r.b*r.U*E r.lo 128/r.V0

def dBound (r : ExactMiddleRow) : ℚ := r.b/r.Z*r.cutFactor

def finalFee (r : ExactMiddleRow) (rs : Array PrefixTicket) : ℚ :=
  r.endpoint+(if r.hi≤67*128 then r.T rs else r.T rs/(1-r.dBound))

def good (r : ExactMiddleRow) (rs : Array PrefixTicket) : Prop :=
  r.lo<r.hi ∧ 15≤r.U ∧ 0<r.iz ∧ r.iz+2≤r.iy ∧ 0<r.mass ∧ 0<r.v ∧ r.hi≤r.lo+2*r.iy ∧
  (PrefixTicket.readAt rs r.traceIndex).x=r.U ∧ 0<r.G0 rs ∧
  blocksCover r.U 0 (quotientIndices_read rs r.blockIndices) ∧
  r.U*prec≤lower (r.iy-2) 128 ∧ 5*prec≤lower r.iz 128 ∧
  0<lower r.lo 128 ∧ 0<lower r.lo 256 ∧ 0<lower (r.lo+2*r.iy-r.hi) 256 ∧ 0<lower r.iz 128 ∧
  (3≤r.cut0 ∧ r.next0<300 ∧ r.cut0≤r.next0 ∧
    (divisorCut true r.next0).card=(divisorCut true r.cut0).card+1 ∧
    prec<(2*∏ p∈divisorCut true r.next0,p)*negLower r.hi 128) ∧
  (3≤r.cut1 ∧ r.next1<300 ∧ r.cut1≤r.next1 ∧
    (divisorCut false r.next1).card=(divisorCut false r.cut1).card+1 ∧
    prec<(2*∏ p∈divisorCut false r.next1,p)*negLower r.hi 128) ∧
  (r.oldmass≤r.mass ∨ principalFeeInt r.hi r.iz r.iy r.sigma≤r.mass) ∧
  E r.iz 128<1 ∧ 0≤r.gramFee rs ∧
  0<1-2*r.cutFactor*(1+r.gramFee rs/r.M) ∧
  0≤r.T rs ∧ r.dBound≤0.30 ∧ (r.hi≤67*128→ r.T rs≤0.30) ∧
  r.finalFee rs≤(r.fee:ℚ)/middleScale
instance (r : ExactMiddleRow) (rs : Array PrefixTicket) : Decidable (r.good rs) := by unfold good; infer_instance

end ExactMiddleRow
end
end Second.Frames

