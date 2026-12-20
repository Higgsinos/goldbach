import Second.Flow.CellTable
import Second.Flow.StreamCheck

namespace Second.Flow.Compact

structure ProfileGroup where
  H : ℕ
  K : ℕ
  k : ℕ
  count : ℕ
  emax : ℕ
  requests : List EndpointRequest

/-- Exactly the ordinary prices consumed by the combined counting inequality. -/
def wantedPrices (c : CellData) : List PriceRequest :=
  [⟨c.root,true,c.neg⟩,⟨c.root-c.markY,false,c.posY⟩]++
    if c.lo<106*128 then
      [⟨c.root-(if c.hi>67*128 then c.markY else c.markY-160),false,c.posSq1⟩,
        ⟨c.root-c.markY-96,false,c.posSq2⟩] else []

def wantedTags (c : CellData) : List TagRequest :=
  [⟨c.root,c.markY,c.tagY⟩]

def cellRequest (c : CellData) : EndpointRequest := ⟨c.endpoint,wantedPrices c,wantedTags c⟩

def cellMatchWith (c : CellData) (p : ProfileGroup) : Bool :=
  let r := p.requests[c.row]?.getD ⟨0,[],[]⟩
  decide (c.group<25 ∧ c.row<p.requests.length ∧ p.H=c.H ∧ p.K=c.K ∧ p.k=c.k ∧ p.count=29 ∧
    SpectralChen.Lanes.firstBin c.K≤c.endpoint ∧ c.endpoint≤p.emax ∧ r.endpoint=c.endpoint) &&
      (wantedPrices c).all (fun x=>r.prices.contains x) && (wantedTags c).all (fun x=>r.tags.contains x)

theorem cell_prices_of_match (c : CellData) (p : ProfileGroup)
    (hm : cellMatchWith c p=true)
    (hverified : compactGroupCheck p.H p.K p.k p.count p.emax p.requests=true) :
    (packedProfile c.H c.K c.k 29 c.endpoint).1=true ∧
    (∀ a∈wantedPrices c,packedPriceAt (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.negative a.index≤a.upper) ∧
    (∀ a∈wantedTags c,packedTagNum (packedProfile c.H c.K c.k 29 c.endpoint).2 c.K c.k a.index c.endpoint a.stop≤a.upper) := by
  let r := p.requests[c.row]?.getD ⟨0,[],[]⟩
  simp only [cellMatchWith,Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hg,hr,hH,hK,hk,hcount,hlo,hhi,he⟩,hp⟩,ht⟩ := hm
  change r.endpoint=c.endpoint at he
  have hrm : r∈p.requests := by
    unfold r
    simp [List.getElem?_eq_getElem hr]
  have hs := compactGroup_sound p.H p.K p.k p.count p.emax p.requests hverified r hrm
    (by rw [hK,he]; exact hlo) (by rw [he]; exact hhi)
  rw [hH,hK,hk,hcount,he] at hs
  refine ⟨hs.1,?_,?_⟩
  · intro a ha
    have ha' := List.all_eq_true.mp hp a ha
    exact requestTest_prices _ _ _ _ _ hs.2 a (List.contains_iff_mem.mp ha')
  · intro a ha
    have ha' := List.all_eq_true.mp ht a ha
    exact requestTest_tags _ _ _ _ _ hs.2 a (List.contains_iff_mem.mp ha')

end Second.Flow.Compact

