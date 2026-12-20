import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G4
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked32 : r32.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked33 : r33.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem checked34 : r34.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

namespace R35
def t0 : List (ℕ×ℕ) := [(1,515716668248915),(13,292463694583187),(17,277961424506869),(19,272455416411877)]
theorem checked0 : t0.all (fun p=>decide (r35.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,263682623325460),(221,218675652602187),(247,218832699039601),(323,219932389174449)]
theorem checked1 : t1.all (fun p=>decide (r35.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,219514690267885),(391,221300588064158),(437,222307460676879)]
theorem checked2 : t2.all (fun p=>decide (r35.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r35 := by decide +kernel
theorem costs : ∀ p∈tbl,r35.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r35.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r35.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(103143333649783:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(3862416013641894151:ℚ)/3272500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(19879604782017:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(58573489741373403:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(997049734959009733:ℚ)/1338750000000000 := by decide +kernel
theorem energy_read : energyWith r35 (readCost tbl)=(59387002468498640059:ℚ)/8415000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r35.price≤(r35.fee:ℚ)/shortScale := by
  rw [priceWith_eq r35 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R35

theorem checked35 : r35.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R35.price
  · decide +kernel

namespace R36
def t0 : List (ℕ×ℕ) := [(1,513349527604869),(13,291102259257749),(17,276665992112617),(19,271185049030201)]
theorem checked0 : t0.all (fun p=>decide (r36.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,262452191747177),(221,217647448742158),(247,217803456656481),(323,218897277407874)]
theorem checked1 : t1.all (fun p=>decide (r36.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,218481740380717),(391,220258562512283),(437,221260426004944)]
theorem checked2 : t2.all (fun p=>decide (r36.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r36 := by decide +kernel
theorem costs : ∀ p∈tbl,r36.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r36.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r36.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(513349527604869:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5766620421421235927:ℚ)/4908750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(108823724371079:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(58297907266464303:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(496177802459107109:ℚ)/669375000000000 := by decide +kernel
theorem energy_read : energyWith r36 (readCost tbl)=(413765626305293126329:ℚ)/58905000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r36.price≤(r36.fee:ℚ)/shortScale := by
  rw [priceWith_eq r36 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R36

theorem checked36 : r36.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R36.price
  · decide +kernel

namespace R37
def t0 : List (ℕ×ℕ) := [(1,511369837537663),(13,289908747863343),(17,275526057423037),(19,270065477882380)]
theorem checked0 : t0.all (fun p=>decide (r37.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,261365063879340),(221,216716885421941),(247,216871108160255),(323,217957648950723)]
theorem checked1 : t1.all (fun p=>decide (r37.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,217544625850453),(391,219311323237145),(437,220307879155577)]
theorem checked2 : t2.all (fun p=>decide (r37.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r37 := by decide +kernel
theorem costs : ∀ p∈tbl,r37.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r37.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r37.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(511369837537663:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5742850943768399497:ℚ)/4908750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(216716885421941:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(58048009263129861:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(197618043531998771:ℚ)/267750000000000 := by decide +kernel
theorem energy_read : energyWith r37 (readCost tbl)=(412038491135855827843:ℚ)/58905000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r37.price≤(r37.fee:ℚ)/shortScale := by
  rw [priceWith_eq r37 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R37

theorem checked37 : r37.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R37.price
  · decide +kernel

namespace R38
def t0 : List (ℕ×ℕ) := [(1,508717382964677),(13,288436960320611),(17,274129816752170),(19,268697909508491)]
theorem checked0 : t0.all (fun p=>decide (r38.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,260043180449749),(221,215633900914396),(247,215787857128246),(323,216870142001492)]
theorem checked1 : t1.all (fun p=>decide (r38.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,216458850446351),(391,218217859004382),(437,219209896630697)]
theorem checked2 : t2.all (fun p=>decide (r38.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r38 := by decide +kernel
theorem costs : ∀ p∈tbl,r38.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r38.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r38.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(508717382964677:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(571375308316445023:ℚ)/490875000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(53908475228599:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(28879109728255077:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(327720884916685849:ℚ)/446250000000000 := by decide +kernel
theorem energy_read : energyWith r38 (readCost tbl)=(136653509158724841727:ℚ)/19635000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r38.price≤(r38.fee:ℚ)/shortScale := by
  rw [priceWith_eq r38 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R38

theorem checked38 : r38.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R38.price
  · decide +kernel

namespace R39
def t0 : List (ℕ×ℕ) := [(1,539515430137376),(13,302945274631965),(17,287352862295830),(19,281412480129154)]
theorem checked0 : t0.all (fun p=>decide (r39.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,271917619837310),(221,220604687876544),(247,220550845679925),(323,221175259850670)]
theorem checked1 : t1.all (fun p=>decide (r39.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,220889612791726),(391,222232618475309),(437,223068678844477)]
theorem checked2 : t2.all (fun p=>decide (r39.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r39 := by decide +kernel
theorem costs : ∀ p∈tbl,r39.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r39.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r39.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(16859857191793:ℚ)/31250000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1197565851623956609:ℚ)/981750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(3446948248071:ℚ)/13427734375 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(693758805495039:ℚ)/1375000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1001678092894451389:ℚ)/1338750000000000 := by decide +kernel
theorem energy_read : energyWith r39 (readCost tbl)=(106293297946425162631:ℚ)/14726250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r39.price≤(r39.fee:ℚ)/shortScale := by
  rw [priceWith_eq r39 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R39

theorem checked39 : r39.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R39.price
  · decide +kernel

def rows : List ShortBesselRow := [r32,r33,r34,r35,r36,r37,r38,r39]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,decide_true,Bool.true_and]
end G4
end Second.Early.ShortBesselRows
