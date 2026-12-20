import Second.Frames.MiddleFrameCheck

/-! The large prefix table has a balanced reader.  Substitution of the
array lookup gives the original price definitionally, including both
choices for the divisor 7.  All numerical decisions are kernel reductions. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower)
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Window.Fast (D)


def blocksAt (read : ℕ → PrefixTicket) (ks : List QuotientIndices) : List QuotientBlock :=
  ks.map (fun i => ⟨read i.left, read i.right, read i.inner⟩)

def indexedG0 (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : ℚ := ((rs r.traceIndex).read 0:ℚ)/middleScale

def indexedDelta (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) (omit7 : Bool) : ℚ :=
  let blocks:=blocksAt rs r.blockIndices
  let p0:=quotientModeMajor blocks false omit7 r.band
  let p1:=quotientModeMajor blocks true omit7 r.band
  let beta:=(middleConstantsRat r.band).2.1
  3*r.b/2*(rootUp r.S*E r.lo 256*p0+rootUp beta*E (r.lo+2*r.iy-r.hi) 256*p1)

def indexedDeltaLoss (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : ℚ :=
  max (r.indexedDelta rs false*divisorRat true r.cut0) (r.indexedDelta rs true*divisorRat false r.cut1)

def indexedGramFee (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : ℚ := r.indexedDeltaLoss rs / r.indexedG0 rs

def indexedT (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : ℚ :=
  3*(r.M+r.indexedGramFee rs)/(8*r.V0*r.indexedG0 rs*(1-2*r.cutFactor*(1+r.indexedGramFee rs/r.M)))

def indexedFinalFee (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : ℚ :=
  r.endpoint+(if r.hi≤67*128 then r.indexedT rs else r.indexedT rs/(1-r.dBound))

def indexedFrameGood (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : Prop :=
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
  E r.iz 128<1 ∧ 0≤r.indexedGramFee rs ∧
  0<1-2*r.cutFactor*(1+r.indexedGramFee rs/r.M) ∧
  0≤r.indexedT rs ∧ r.dBound≤0.30 ∧ (r.hi≤67*128→ r.indexedT rs≤0.30) ∧
  r.indexedFinalFee rs≤(r.fee:ℚ)/middleScale
instance (r : ExactMiddleRow) (rs : ℕ → PrefixTicket) : Decidable (r.indexedFrameGood rs) := by unfold indexedFrameGood; infer_instance


set_option maxHeartbeats 1200000 in
theorem good_of_indexed {r : ExactMiddleRow} {rs : Array PrefixTicket}
    {f : ℕ → PrefixTicket} (he : PrefixTicket.readAt rs = f)
    (hs : r.sourceGood) (hf : r.indexedFrameGood f) : r.good rs := by
  apply good_of_frame hs
  rw [← he] at hf
  exact hf

end
end Second.Frames.ExactMiddleRow
