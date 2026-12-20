import Second.Flow.MidFinalCore
import Second.Flow.MidFeeGap
import Second.Flow.ProfileMiddleTable

namespace Second.Flow.Compact
open Real SignedReflection.Targets Second.Rows Second.Rows.ActualDensity
open scoped Classical
noncomputable section

/-- The exact finite middle fee certificate is read against the same
physical row as the measured ordinary spectrum. -/
theorem compact_mid_positive_of_reflection (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0 < N)
    (hL : 56 ≤ log N) (hR : log N < 106)
    (reflectedFee : ∀ f∈midFees,∀ c : Cell N,
      (f.lo:ℝ)/128 ≤ log N → log N ≤ (f.hi:ℝ)/128 →
      c.Z=(f.iz:ℝ)/128 → c.Y=(f.iy:ℝ)/128 → c.b=(f.hi:ℝ)/128 →
      c.Bstar=((N:ℝ)/6)*activeSurvival N c.Z →
      c.F₃ ≤ (f.fee:ℝ)/10^9+(if f.hi ≤ 67*128 then inactiveCredit N c.Z c.Y/2 else 0)) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  apply compact_mid_positive_of_prices G hN hNpos hL hR
  · intro a ha hm
    obtain ⟨hcheck,hprice,htags⟩ := cell_prices_middle ha hm
    have hn := hprice ⟨a.root,true,a.neg⟩ (by simp [wantedPrices])
    have hY := hprice ⟨a.root-a.markY,false,a.posY⟩ (by simp [wantedPrices])
    have h1 := hprice ⟨a.root-(if midEarly a then a.markY-160 else a.markY),false,a.posSq1⟩ (by
      by_cases he : a.hi ≤ 67*128
      · simp [wantedPrices,hm,midEarly,he,not_lt.mpr he]
      · simp [wantedPrices,hm,midEarly,he,lt_of_not_ge he])
    have h2 := hprice ⟨a.root-a.markY-96,false,a.posSq2⟩ (by simp [wantedPrices,hm])
    have ht := htags ⟨a.root,a.markY,a.tagY⟩ (by simp [wantedTags])
    exact ⟨hcheck,hn,hY,h1,h2,ht⟩
  · intro p hp c ha hb hZ hY hcb hB
    obtain ⟨f,hf,hlo,hhi,hiz,hiy,hgap⟩:=midFee_read hp
    refine ⟨(f.fee:ℝ)/10^9,by positivity,?_,hgap⟩
    have hh := reflectedFee f hf c (by simpa only [hlo] using ha) (by simpa only [hhi] using hb)
      (by simpa only [hiz] using hZ) (by simpa only [hiy] using hY) (by simpa only [hhi] using hcb) hB
    simpa only [hhi,midEarly,decide_eq_true_eq] using hh

end
end Second.Flow.Compact

