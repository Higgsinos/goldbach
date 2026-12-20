import Second.Frames.MiddleIndexedPrice

/-! For the longest quotient lists, certify the three integer moments of
each of the four modes separately.  Their substitution uses no further
rounding and is an equality before the final rational comparison. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower)
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Window.Fast (D)



abbrev Moment3 := ℕ × ℕ × ℕ
abbrev FourModes := Moment3 × Moment3 × Moment3 × Moment3

def measure3 (bs : List QuotientBlock) (half omit7 : Bool) : Moment3 :=
  (quotientPrice bs half omit7 0, quotientPrice bs half omit7 1, quotientPrice bs half omit7 2)

def mode3 (v : FourModes) (half omit7 : Bool) : Moment3 :=
  if omit7 then (if half then v.2.2.2 else v.2.2.1) else (if half then v.2.1 else v.1)

def fourMeasures (bs : List QuotientBlock) : FourModes :=
  (measure3 bs false false, measure3 bs true false, measure3 bs false true, measure3 bs true true)

def scalar3 (v : FourModes) (half omit7 : Bool) (k : Fin 3) : ℚ :=
  let w := mode3 v half omit7
  let term (i n : ℕ) := coeffBlockRat half k i*(n:ℚ)/(middleScale:ℚ)^3
  term 0 w.1 + term 1 w.2.1 + term 2 w.2.2

theorem scalar3_read (bs : List QuotientBlock) (half omit7 : Bool) (k : Fin 3) :
    quotientModeMajor bs half omit7 k = scalar3 (fourMeasures bs) half omit7 k := by
  cases omit7 <;> cases half <;>
    simp only [quotientModeMajor, sum_range_succ, sum_range_zero, zero_add, scalar3,
      fourMeasures, mode3, measure3, Bool.false_eq_true, ite_false, ite_true]

theorem fourMeasures_join {bs : List QuotientBlock} {v : FourModes}
    (ha : measure3 bs false false = v.1)
    (hb : measure3 bs true false = v.2.1)
    (hc : measure3 bs false true = v.2.2.1)
    (hd : measure3 bs true true = v.2.2.2) : fourMeasures bs = v := by
  unfold fourMeasures
  rw [ha, hb, hc, hd]

def pricedDelta (r : ExactMiddleRow) (v : FourModes) (omit7 : Bool) : ℚ :=
  let p0:=scalar3 v false omit7 r.band
  let p1:=scalar3 v true omit7 r.band
  let beta:=(middleConstantsRat r.band).2.1
  3*r.b/2*(rootUp r.S*E r.lo 256*p0+rootUp beta*E (r.lo+2*r.iy-r.hi) 256*p1)

def pricedDeltaLoss (r : ExactMiddleRow) (v : FourModes) : ℚ :=
  max (r.pricedDelta v false*divisorRat true r.cut0) (r.pricedDelta v true*divisorRat false r.cut1)

def pricedGramFee (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (v : FourModes) : ℚ := r.pricedDeltaLoss v / r.indexedG0 rs

def pricedT (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (v : FourModes) : ℚ :=
  3*(r.M+r.pricedGramFee rs v)/(8*r.V0*r.indexedG0 rs*(1-2*r.cutFactor*(1+r.pricedGramFee rs v/r.M)))

def pricedFinalFee (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (v : FourModes) : ℚ :=
  r.endpoint+(if r.hi≤67*128 then r.pricedT rs v else r.pricedT rs v/(1-r.dBound))

def pricedFrameGood (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (v : FourModes) : Prop :=
  r.lo<r.hi ∧ 15≤r.U ∧ 0<r.iz ∧ r.iz+2≤r.iy ∧ 0<r.mass ∧ 0<r.v ∧ r.hi≤r.lo+2*r.iy ∧
  (rs r.traceIndex).x=r.U ∧ 0<r.indexedG0 rs ∧
  blocksCover r.U 0 (blocksAt rs r.blockIndices) ∧
  r.U*prec≤lower (r.iy-2) 128 ∧ 5*prec≤lower r.iz 128 ∧
  0<lower r.lo 128 ∧ 0<lower r.lo 256 ∧ 0<lower (r.lo+2*r.iy-r.hi) 256 ∧ 0<lower r.iz 128 ∧
  (3≤r.cut0 ∧ r.next0<300 ∧ r.cut0≤r.next0 ∧
    (divisorCut true r.next0).card=(divisorCut true r.cut0).card+1 ∧
    prec<(2*∏ p∈divisorCut true r.next0,p)*negLower r.hi 128) ∧
  (3≤r.cut1 ∧ r.next1<300 ∧ r.cut1≤r.next1 ∧
    (divisorCut false r.next1).card=(divisorCut false r.cut1).card+1 ∧
    prec<(2*∏ p∈divisorCut false r.next1,p)*negLower r.hi 128) ∧
  E r.iz 128<1 ∧ 0≤r.pricedGramFee rs v ∧
  0<1-2*r.cutFactor*(1+r.pricedGramFee rs v/r.M) ∧
  0≤r.pricedT rs v ∧ r.dBound≤0.30 ∧ (r.hi≤67*128→ r.pricedT rs v≤0.30) ∧
  r.pricedFinalFee rs v≤(r.fee:ℚ)/middleScale
instance (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (v : FourModes) : Decidable (r.pricedFrameGood rs v) := by unfold pricedFrameGood; infer_instance


set_option maxHeartbeats 2000000 in
theorem good_of_modes {r : ExactMiddleRow} {rs : Array PrefixTicket} {f : ℕ → PrefixTicket}
    (he : PrefixTicket.readAt rs = f) (hs : r.sourceGood) {v : FourModes}
    (hm : fourMeasures (blocksAt f r.blockIndices) = v)
    (hf : r.pricedFrameGood f v) : r.good rs := by
  apply good_of_indexed he hs
  simp only [indexedFrameGood, indexedFinalFee, indexedT, indexedGramFee,
    indexedDeltaLoss, indexedDelta, scalar3_read, hm]
  exact hf

end
end Second.Frames.ExactMiddleRow
