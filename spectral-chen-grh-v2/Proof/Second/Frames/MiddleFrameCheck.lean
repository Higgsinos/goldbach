import Second.Frames.MiddleExactAdapter

/-! The principal price is already part of the source ticket.  Check the
remaining Gram data once and reuse the same certified principal inequality. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames.ExactMiddleRow
noncomputable section
open SpectralChen.Resolvent.Finite (prec lower)
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Window.Fast (D)

def frameGood (r : ExactMiddleRow) (rs : Array PrefixTicket) : Prop :=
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
  E r.iz 128<1 ∧ 0≤r.gramFee rs ∧
  0<1-2*r.cutFactor*(1+r.gramFee rs/r.M) ∧
  0≤r.T rs ∧ r.dBound≤0.30 ∧ (r.hi≤67*128→ r.T rs≤0.30) ∧
  r.finalFee rs≤(r.fee:ℚ)/middleScale
instance (r : ExactMiddleRow) (rs : Array PrefixTicket) : Decidable (r.frameGood rs) := by unfold frameGood; infer_instance

theorem good_of_frame {r : ExactMiddleRow} {rs : Array PrefixTicket}
    (hs : r.sourceGood) (hf : r.frameGood rs) : r.good rs := by
  have hprice : r.oldmass ≤ r.mass ∨ principalFeeInt r.hi r.iz r.iy r.sigma ≤ r.mass := by
    rcases hs.2.1.2 with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
  unfold frameGood at hf
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, tail⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hprice, tail⟩

end
end Second.Frames.ExactMiddleRow
