import Second.Flow.HighFinalCore
import Second.Flow.ProfileTable

namespace Second.Flow.Compact
open Real SignedReflection.Targets

theorem compact_high_positive (G : GRH) {N : ℕ} (hN : Even N) (hNpos : 0<N)
    (hL : 106≤log N) (hR : log N<4600) :
    0<SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  apply compact_high_positive_of_prices G hN hNpos hL hR
  intro a ha hla
  obtain ⟨hcheck,hprices,htags⟩ := cell_prices ha hla
  exact ⟨hcheck,hprices ⟨a.root,true,a.neg⟩ (by simp [wantedPrices]),
    hprices ⟨a.root-a.markY,false,a.posY⟩ (by simp [wantedPrices]),
    htags ⟨a.root,a.markY,a.tagY⟩ (by simp [wantedTags])⟩

end Second.Flow.Compact
