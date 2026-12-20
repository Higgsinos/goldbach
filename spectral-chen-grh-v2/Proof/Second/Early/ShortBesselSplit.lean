import Second.Early.ShortBesselData

/-! An independently checked integer clock may supply each directed
column cost. The joint ordinary and pair energy uses exactly the same
entries through its literal list of required moduli. -/
namespace Second.Early
open ShortBesselRow
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def neededCosts (r : ShortBesselRow) : List ℕ :=
  let ps:=shortEligible r.U
  1::(ps++ps.flatMap (fun p=>(ps.filter (fun q=>q<p)).map (fun q=>p*q)))

def readCost (tbl : List (ℕ×ℕ)) (d : ℕ) : ℚ :=
  (((tbl.find? (fun p=>p.1==d)).map Prod.snd).getD 0:ℚ)/shortScale

def energyWith (r : ShortBesselRow) (pay : ℕ→ℚ) : ℚ :=
  let ps := shortEligible r.U
  pay 1+3*(ps.map (fun p=>localFactor p*pay p)).sum+
    2*(ps.map (fun p=>((ps.filter (fun q=>q<p)).map (fun q=>localFactor p*localFactor q*pay (p*q))).sum)).sum

def priceWith (r : ShortBesselRow) (pay : ℕ→ℚ) : ℚ :=
  r.base/r.G*(r.M+3*r.b/2*energyWith r pay*shortExpInv r.lo 800)+1/10^7

theorem energyWith_eq (r : ShortBesselRow) (pay : ℕ→ℚ) (h : ∀ d∈neededCosts r,r.cost d=pay d) :
    r.energy=energyWith r pay := by
  have h0 := h 1 (by simp [neededCosts])
  have h1 : (shortEligible r.U).map (fun p=>localFactor p*r.cost p)=
      (shortEligible r.U).map (fun p=>localFactor p*pay p) := by
    apply List.map_congr_left
    intro p hp
    rw [h p (by simp [neededCosts,hp])]
  have h2 : (shortEligible r.U).map (fun p=>(((shortEligible r.U).filter (fun q=>q<p)).map (fun q=>localFactor p*localFactor q*r.cost (p*q))).sum)=
      (shortEligible r.U).map (fun p=>(((shortEligible r.U).filter (fun q=>q<p)).map (fun q=>localFactor p*localFactor q*pay (p*q))).sum) := by
    apply List.map_congr_left
    intro p hp
    congr 1
    apply List.map_congr_left
    intro q hq
    have hm : p*q∈neededCosts r := by
      unfold neededCosts
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hq⟩))
    rw [h (p*q) hm]
  unfold ShortBesselRow.energy energyWith
  dsimp only
  rw [h0,h1,h2]

theorem readCost_eq (r : ShortBesselRow) (tbl : List (ℕ×ℕ))
    (hkeys : tbl.map Prod.fst=neededCosts r)
    (hc : ∀ p∈tbl,r.cost p.1=(p.2:ℚ)/shortScale) {d : ℕ} (hd : d∈neededCosts r) :
    r.cost d=readCost tbl d := by
  rw [←hkeys] at hd
  obtain ⟨p,hp,he⟩:=List.mem_map.mp hd
  have hs : (tbl.find? (fun q=>q.1==d)).isSome := List.find?_isSome.mpr ⟨p,hp,beq_iff_eq.mpr he⟩
  obtain ⟨q,hq⟩:=Option.isSome_iff_exists.mp hs
  have hb : (q.1==d)=true := List.find?_some (p:=fun x : ℕ×ℕ => x.1==d) hq
  have hkey : q.1=d := beq_iff_eq.mp hb
  have hh := hc q (List.mem_of_find?_eq_some hq)
  rw [hkey] at hh
  unfold readCost
  rw [hq]
  exact hh

theorem priceWith_eq (r : ShortBesselRow) (tbl : List (ℕ×ℕ))
    (hkeys : tbl.map Prod.fst=neededCosts r)
    (hc : ∀ p∈tbl,r.cost p.1=(p.2:ℚ)/shortScale) :
    r.price=priceWith r (readCost tbl) := by
  unfold ShortBesselRow.price priceWith
  rw [energyWith_eq r (readCost tbl) (fun d hd=>readCost_eq r tbl hkeys hc hd)]

end Second.Early

