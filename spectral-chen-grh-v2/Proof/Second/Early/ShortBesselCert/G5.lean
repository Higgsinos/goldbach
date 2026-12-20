import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G5
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R40
def t0 : List (ℕ×ℕ) := [(1,537183999889048),(13,301605531938863),(17,286079658088507),(19,280164641029599)]
theorem checked0 : t0.all (fun p=>decide (r40.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,270710330414819),(221,219612941418820),(247,219558865550553),(323,220179367972002)]
theorem checked1 : t1.all (fun p=>decide (r40.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,219895317495047),(391,221231215715961),(437,222063085149725)]
theorem checked2 : t2.all (fun p=>decide (r40.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r40 := by decide +kernel
theorem costs : ∀ p∈tbl,r40.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r40.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r40.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(67147999986131:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5961294309193581527:ℚ)/4908750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(10980647070941:ℚ)/42968750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(58704123421628919:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(332388471975280397:ℚ)/446250000000000 := by decide +kernel
theorem energy_read : energyWith r40 (readCost tbl)=(35273335880677706561:ℚ)/4908750000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r40.price≤(r40.fee:ℚ)/shortScale := by
  rw [priceWith_eq r40 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R40

theorem checked40 : r40.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R40.price
  · decide +kernel

namespace R41
def t0 : List (ℕ×ℕ) := [(1,535250651135043),(13,300437239244340),(17,284964968075353),(19,279070413976527)]
theorem checked0 : t0.all (fun p=>decide (r41.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,269648829835247),(221,218718585828076),(247,218663443573194),(323,219278431536566)]
theorem checked1 : t1.all (fun p=>decide (r41.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,218996382802104),(391,220323947242891),(437,221151259663220)]
theorem checked2 : t2.all (fun p=>decide (r41.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r41 := by decide +kernel
theorem costs : ∀ p∈tbl,r41.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r41.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r41.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(535250651135043:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(134955808478789677:ℚ)/111562500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(54679646457019:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(29232158922603951:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(35467096834373777:ℚ)/47812500000000 := by decide +kernel
theorem energy_read : energyWith r41 (readCost tbl)=(84321118543475678143:ℚ)/11781000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r41.price≤(r41.fee:ℚ)/shortScale := by
  rw [priceWith_eq r41 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R41

theorem checked41 : r41.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R41.price
  · decide +kernel

namespace R42
def t0 : List (ℕ×ℕ) := [(1,533005889127527),(13,299143528318386),(17,283735219156901),(19,277865049923212)]
theorem checked0 : t0.all (fun p=>decide (r42.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,268482449324341),(221,217758977707496),(247,217703553299242),(323,218314626137153)]
theorem checked1 : t1.all (fun p=>decide (r42.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(299,218034159051400),(391,219354720328514),(437,220177926702404)]
theorem checked2 : t2.all (fun p=>decide (r42.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2
theorem keys : tbl.map Prod.fst=neededCosts r42 := by decide +kernel
theorem costs : ∀ p∈tbl,r42.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r42.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r42.U=[13,17,19,23] := by decide +kernel
theorem price0 : readCost tbl 1=(533005889127527:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1689264512650516751:ℚ)/1402500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(27219872213437:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(29103755172750933:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(35311112361184603:ℚ)/47812500000000 := by decide +kernel
theorem energy_read : energyWith r42 (readCost tbl)=(59967990645030291847:ℚ)/8415000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23] <;> norm_num
theorem price : r42.price≤(r42.fee:ℚ)/shortScale := by
  rw [priceWith_eq r42 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R42

theorem checked42 : r42.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R42.price
  · decide +kernel

namespace R43
def t0 : List (ℕ×ℕ) := [(1,561741366820436),(13,311993509941663),(17,295262956445596),(19,288864899378627)]
theorem checked0 : t0.all (fun p=>decide (r43.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,278603400787755),(29,267372563552360),(221,220110999125865),(247,219792144011958)]
theorem checked1 : t1.all (fun p=>decide (r43.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(323,219808375874784),(299,219693346639347),(391,220458514883895),(437,221067109959267)]
theorem checked2 : t2.all (fun p=>decide (r43.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(377,220295232335055),(493,221909344314134),(551,222848002993644),(667,224804873890800)]
theorem checked3 : t3.all (fun p=>decide (r43.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3
theorem keys : tbl.map Prod.fst=neededCosts r43 := by decide +kernel
theorem costs : ∀ p∈tbl,r43.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r43.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r43.U=[13,17,19,23,29] := by decide +kernel
theorem price0 : readCost tbl 1=(140435341705109:ℚ)/250000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6146092045270462079:ℚ)/4016250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(44022199825173:ℚ)/171875000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(29343322528542909:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(4418761852951197:ℚ)/5950000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(4655909855525928839:ℚ)/4733437500000000 := by decide +kernel
theorem energy_read : energyWith r43 (readCost tbl)=(5240215264126187659:ℚ)/517719726562500 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29] <;> norm_num
theorem price : r43.price≤(r43.fee:ℚ)/shortScale := by
  rw [priceWith_eq r43 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R43

theorem checked43 : r43.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R43.price
  · decide +kernel

namespace R44
def t0 : List (ℕ×ℕ) := [(1,558711991884669),(13,310374949524843),(17,293736225846413),(19,287373240646747)]
theorem checked0 : t0.all (fun p=>decide (r44.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,277167958031589),(29,265998632999460),(221,219001951562519),(247,218685679022922)]
theorem checked1 : t1.all (fun p=>decide (r44.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(323,218704088064173),(299,218589000541803),(391,219352494323631),(437,219958901629269)]
theorem checked2 : t2.all (fun p=>decide (r44.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(377,219189743519838),(493,220797831676355),(551,221732617306190),(667,223681082366547)]
theorem checked3 : t3.all (fun p=>decide (r44.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3
theorem keys : tbl.map Prod.fst=neededCosts r44 := by decide +kernel
theorem costs : ∀ p∈tbl,r44.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r44.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r44.U=[13,17,19,23,29] := by decide +kernel
theorem price0 : readCost tbl 1=(558711991884669:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(11209650291992776697:ℚ)/7363125000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(219001951562519:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(29195753146282653:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(329743823752191677:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1853037507090007097:ℚ)/1893375000000000 := by decide +kernel
theorem energy_read : energyWith r44 (readCost tbl)=(5338585762122124910509:ℚ)/530145000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29] <;> norm_num
theorem price : r44.price≤(r44.fee:ℚ)/shortScale := by
  rw [priceWith_eq r44 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R44

theorem checked44 : r44.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R44.price
  · decide +kernel

namespace R45
def t0 : List (ℕ×ℕ) := [(1,592564313086983),(13,326425753778648),(17,308377753004021),(19,301456626838726)]
theorem checked0 : t0.all (fun p=>decide (r45.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,290328197139112),(29,278098823592408),(221,224475348689579),(247,223922154600631)]
theorem checked1 : t1.all (fun p=>decide (r45.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(323,223415939072386),(299,223445207354352),(391,223729407178295),(437,224155006049996)]
theorem checked2 : t2.all (fun p=>decide (r45.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(377,223628172627259),(493,224809311724345),(551,225583981496839),(667,227279371281701)]
theorem checked3 : t3.all (fun p=>decide (r45.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3
theorem keys : tbl.map Prod.fst=neededCosts r45 := by decide +kernel
theorem costs : ∀ p∈tbl,r45.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r45.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r45.U=[13,17,19,23,29] := by decide +kernel
theorem price0 : readCost tbl 1=(592564313086983:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(23514560728283018363:ℚ)/14726250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(224475348689579:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(59720394828640137:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(50472027218756597:ℚ)/66937500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(235794366562680523:ℚ)/236671875000000 := by decide +kernel
theorem energy_read : energyWith r45 (readCost tbl)=(5528292551057814201691:ℚ)/530145000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29] <;> norm_num
theorem price : r45.price≤(r45.fee:ℚ)/shortScale := by
  rw [priceWith_eq r45 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R45

theorem checked45 : r45.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R45.price
  · decide +kernel

namespace R46
def t0 : List (ℕ×ℕ) := [(1,590180506660136),(13,325069088487859),(17,307092683957888),(19,300199051726065)]
theorem checked0 : t0.all (fun p=>decide (r46.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,289114862200288),(29,276934132219631),(221,223520567751061),(247,222969073355395)]
theorem checked1 : t1.all (fun p=>decide (r46.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(323,222463503039338),(299,222493072048779),(391,222774611112294),(437,223197816239391)]
theorem checked2 : t2.all (fun p=>decide (r46.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(377,222674000558772),(493,223848716010105),(551,224619523684955),(667,226306741130889)]
theorem checked3 : t3.all (fun p=>decide (r46.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3
theorem keys : tbl.map Prod.fst=neededCosts r46 := by decide +kernel
theorem costs : ∀ p∈tbl,r46.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r46.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r46.U=[13,17,19,23,29] := by decide +kernel
theorem price0 : readCost tbl 1=(73772563332517:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(140498794756094215559:ℚ)/88357500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(223520567751061:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(59466007304170941:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(335044658524706443:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(313048902709285609:ℚ)/315562500000000 := by decide +kernel
theorem energy_read : energyWith r46 (readCost tbl)=(917503913110181944109:ℚ)/88357500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29] <;> norm_num
theorem price : r46.price≤(r46.fee:ℚ)/shortScale := by
  rw [priceWith_eq r46 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R46

theorem checked46 : r46.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R46.price
  · decide +kernel

namespace R47
def t0 : List (ℕ×ℕ) := [(1,587501707137863),(13,323596167555550),(17,305701416155280),(19,298839094227574)]
theorem checked0 : t0.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,287805246240262),(29,275679836437625),(31,272443701026153),(221,222509054123164)]
theorem checked1 : t1.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,221960093764381),(323,221456899795718),(299,221486310051413),(391,221766660216424)]
theorem checked2 : t2.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,222187984411141),(377,221666493617891),(493,222835975156551),(551,223603327907316)]
theorem checked3 : t3.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,225282966449564),(403,221864037609281),(527,223276982716020),(589,224138801087066)]
theorem checked4 : t4.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,225972225842128),(899,228757937918890)]
theorem checked5 : t5.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r47 := by decide +kernel
theorem costs : ∀ p∈tbl,r47.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r47.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r47.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(587501707137863:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(955636058961833861867:ℚ)/512473500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(55627263530791:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(59196923431226211:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1000586134912976579:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(4674489191008665121:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(263190995311157443:ℚ)/213530625000000 := by decide +kernel
theorem energy_read : energyWith r47 (readCost tbl)=(29974490210592034350679:ℚ)/2196315000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r47.price≤(r47.fee:ℚ)/shortScale := by
  rw [priceWith_eq r47 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R47

theorem checked47 : r47.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R47.price
  · decide +kernel

def rows : List ShortBesselRow := [r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,decide_true,Bool.true_and]
end G5
end Second.Early.ShortBesselRows
