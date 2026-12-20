import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G6
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R48
def t0 : List (ℕ×ℕ) := [(1,625590172067210),(13,341917800395225),(17,322468175903127),(19,314990755396929)]
theorem checked0 : t0.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,302940514937245),(29,289649577717363),(31,286091731968370),(221,229252882861808)]
theorem checked1 : t1.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,228449290438623),(323,227384313221970),(299,227567987119157),(391,227337255739948)]
theorem checked2 : t2.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,227566712983505),(377,227302496283512),(493,228019441150300),(551,228618076262243)]
theorem checked3 : t3.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,230032487337296),(403,227381352961371),(527,228357993398052),(589,229057494449322)]
theorem checked4 : t4.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,230636229714528),(899,233151781495717)]
theorem checked5 : t5.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r48 := by decide +kernel
theorem costs : ∀ p∈tbl,r48.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r48.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r48.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(62559017206721:ℚ)/100000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(838828357093686356329:ℚ)/427061250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(14328305178863:ℚ)/53710937500 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(715945688876637:ℚ)/1375000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1026212123659777343:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1912919671586492093:ℚ)/1893375000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(53790793504455154163:ℚ)/42706125000000000 := by decide +kernel
theorem energy_read : energyWith r48 (readCost tbl)=(21778962292474805144519:ℚ)/1537420500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r48.price≤(r48.fee:ℚ)/shortScale := by
  rw [priceWith_eq r48 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R48

theorem checked48 : r48.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R48.price
  · decide +kernel

namespace R49
def t0 : List (ℕ×ℕ) := [(1,621050442801318),(13,339307410319367),(17,319996168182932),(19,312572080762509)]
theorem checked0 : t0.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,300607914050512),(29,287412039033326),(31,283879651587938),(221,227439251557682)]
theorem checked1 : t1.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,226640106863518),(323,225579158821465),(299,225762617563430),(391,225529490110806)]
theorem checked2 : t2.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,225755439987906),(377,225495567051348),(493,226202782973628),(551,226795042429833)]
theorem checked3 : t3.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,228195489619691),(403,225572775636418),(527,226537671173871),(589,227230010469777)]
theorem checked4 : t4.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,228793497195583),(899,231285843372987)]
theorem checked5 : t5.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r49 := by decide +kernel
theorem costs : ∀ p∈tbl,r49.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r49.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r49.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(310525221400659:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(4994283767280440193259:ℚ)/2562367500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(113719625778841:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(355134490535343:ℚ)/687500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(56558652803325227:ℚ)/74375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(431289915600745703:ℚ)/430312500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(2964532716724034763:ℚ)/2372562500000000 := by decide +kernel
theorem energy_read : energyWith r49 (readCost tbl)=(3177760446396762811553:ℚ)/226091250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r49.price≤(r49.fee:ℚ)/shortScale := by
  rw [priceWith_eq r49 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R49

theorem checked49 : r49.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R49.price
  · decide +kernel

namespace R50
def t0 : List (ℕ×ℕ) := [(1,618309212260666),(13,337808563740334),(17,318582533341630),(19,311191206261788)]
theorem checked0 : t0.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,299279835091494),(29,286142192069687),(31,282625392777856),(221,226433983760172)]
theorem checked1 : t1.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,225638353631017),(323,224582054384181),(299,224764713663186),(391,224532577697981)]
theorem checked2 : t2.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,224757513288793),(377,224498809752683),(493,225202862415992),(551,225792489001933)]
theorem checked3 : t3.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,227186720719712),(403,224575667636752),(527,225536261342015),(589,226225525530141)]
theorem checked4 : t4.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,227782076300275),(899,230263375986602)]
theorem checked5 : t5.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r50 := by decide +kernel
theorem costs : ∀ p∈tbl,r50.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r50.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r50.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(309154606130333:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(124305493766126869291:ℚ)/64059187500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(56608495940043:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(60106008918899187:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1013555655374711761:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(116622653993195489:ℚ)/116875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1517877146254691327:ℚ)/1220175000000000 := by decide +kernel
theorem energy_read : energyWith r50 (readCost tbl)=(33478495118865324857:ℚ)/2392500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r50.price≤(r50.fee:ℚ)/shortScale := by
  rw [priceWith_eq r50 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R50

theorem checked50 : r50.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R50.price
  · decide +kernel

namespace R51
def t0 : List (ℕ×ℕ) := [(1,615988672298783),(13,336485855172729),(17,317330809680719),(19,309966828367277)]
theorem checked0 : t0.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,298099578864256),(29,285010653519935),(31,281506900145666),(221,225520429696080)]
theorem checked1 : t1.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,224727197891937),(323,223673291805331),(299,223855740312961),(391,223622746597394)]
theorem checked2 : t2.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,223846055451506),(377,223589353517143),(493,224288841187136),(551,224875391917877)]
theorem checked3 : t3.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,226262819344910),(403,223665465959765),(527,224620476024986),(589,225306267409101)]
theorem checked4 : t4.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,226855365524781),(899,229325249636921)]
theorem checked5 : t5.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r51 := by decide +kernel
theorem costs : ∀ p∈tbl,r51.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r51.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r51.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(615988672298783:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(4952639433581926246213:ℚ)/2562367500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(2819005371201:ℚ)/10742187500 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(59863046233715187:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(252362575983504541:ℚ)/334687500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1045343057447668943:ℚ)/1051875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(3779271866776982051:ℚ)/3050437500000000 := by decide +kernel
theorem energy_read : energyWith r51 (readCost tbl)=(23808199116517822619317:ℚ)/1708245000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r51.price≤(r51.fee:ℚ)/shortScale := by
  rw [priceWith_eq r51 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R51

theorem checked51 : r51.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R51.price
  · decide +kernel

namespace R52
def t0 : List (ℕ×ℕ) := [(1,613638393130257),(13,335156412949740),(17,316073480435265),(19,308737268861229)]
theorem checked0 : t0.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,296914815090779),(29,283875341598387),(31,280384829854321),(221,224607034161979)]
theorem checked1 : t1.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(247,223816340936067),(323,222765151434055),(299,222947298012133),(391,222713757684312)]
theorem checked2 : t2.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(437,222935564744072),(377,222680698044473),(493,223375920409258),(551,223959516628475)]
theorem checked3 : t3.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(667,225340345345811),(403,222756140632380),(527,223705864087141),(589,224388303207045)]
theorem checked4 : t4.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(713,225930153234088),(899,228388867245456)]
theorem checked5 : t5.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5
theorem keys : tbl.map Prod.fst=neededCosts r52 := by decide +kernel
theorem costs : ∀ p∈tbl,r52.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r52.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r52.U=[13,17,19,23,29,31] := by decide +kernel
theorem price0 : readCost tbl 1=(613638393130257:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(109621762317191517137:ℚ)/56941500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(224607034161979:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1084003745739351:ℚ)/2125000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(167558076849873527:ℚ)/223125000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(4684893770908359683:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(35129479640129852381:ℚ)/28470750000000000 := by decide +kernel
theorem energy_read : energyWith r52 (readCost tbl)=(213413374585608213893231:ℚ)/15374205000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31] <;> norm_num
theorem price : r52.price≤(r52.fee:ℚ)/shortScale := by
  rw [priceWith_eq r52 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R52

theorem checked52 : r52.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R52.price
  · decide +kernel

namespace R53
def t0 : List (ℕ×ℕ) := [(1,646963007307845),(13,350569051714757),(17,330002487753240),(19,322074184708101)]
theorem checked0 : t0.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,309266113545030),(29,295083952599364),(31,291275427430916),(37,281750261121199)]
theorem checked1 : t1.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,228220436099004),(247,227132099250893),(323,225408567309780),(299,225777737824321)]
theorem checked2 : t2.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,224916268521647),(437,224895405583641),(377,224964982549537),(493,225084005283113)]
theorem checked3 : t3.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,225445550137851),(667,226467038145286),(403,224891693256567),(527,225279649527650)]
theorem checked4 : t4.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,225745775140336),(713,226937791229728),(899,229007312709197),(481,225027992801381)]
theorem checked5 : t5.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,226101060847027),(703,226833300494039),(851,228458430382064),(1073,231013902200794)]
theorem checked6 : t6.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,231860432015574)]
theorem checked7 : t7.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r53 := by decide +kernel
theorem costs : ∀ p∈tbl,r53.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r53.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r53.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(129392601461569:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5884700093631045779297:ℚ)/2562367500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(57055109024751:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(12083352856752303:ℚ)/23375000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1015884353871301927:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9439174647437528261:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(662622183897875489:ℚ)/533826562500000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(336741440168804874379:ℚ)/226471875000000000 := by decide +kernel
theorem energy_read : energyWith r53 (readCost tbl)=(9723348755666365754811953:ℚ)/538097175000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r53.price≤(r53.fee:ℚ)/shortScale := by
  rw [priceWith_eq r53 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R53

theorem checked53 : r53.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R53.price
  · decide +kernel

namespace R54
def t0 : List (ℕ×ℕ) := [(1,686253129968592),(13,369358257863187),(17,347166025635782),(19,338593255288363)]
theorem checked0 : t0.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,324718237979874),(29,309308892815621),(31,305160827175042),(37,294763838455932)]
theorem checked1 : t1.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,234655951905041),(247,233281870875970),(323,230922006410945),(299,231466817661745)]
theorem checked2 : t2.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,230020306052559),(437,229777192955653),(377,230144425779598),(493,229737805624356)]
theorem checked3 : t3.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,229900660931039),(667,230605973451201),(403,229934175351176),(527,229812997279081)]
theorem checked4 : t4.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,230086966335378),(713,230973599169614),(899,232712530732104),(481,229727309204309)]
theorem checked5 : t5.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,230333762535907),(703,230890643845481),(851,232238086648478),(1073,234494569221786)]
theorem checked6 : t6.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,235262396435576)]
theorem checked7 : t7.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r54 := by decide +kernel
theorem costs : ∀ p∈tbl,r54.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r54.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r54.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(42890820623037:ℚ)/62500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1235866886799796315781:ℚ)/512473500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(234655951905041:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(6197475741450069:ℚ)/11687500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(346491246805414273:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(145943347089719747:ℚ)/143437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1286334250753368797:ℚ)/1016812500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1256093809708145027493:ℚ)/830396875000000000 := by decide +kernel
theorem energy_read : energyWith r54 (readCost tbl)=(1674456798806190845991973:ℚ)/89682862500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r54.price≤(r54.fee:ℚ)/shortScale := by
  rw [priceWith_eq r54 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R54

theorem checked54 : r54.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R54.price
  · decide +kernel

namespace R55
def t0 : List (ℕ×ℕ) := [(1,683760938199674),(13,367953624646116),(17,345840870865028),(19,337298886074225)]
theorem checked0 : t0.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,323473782437607),(29,308119977487842),(31,303986877876470),(37,293627419492356)]
theorem checked1 : t1.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,233734043261848),(247,232364457858594),(323,230011798701253),(299,230555049549867)]
theorem checked2 : t2.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,229112248715448),(437,228869304758802),(377,229236142156678),(493,228829237196928)]
theorem checked3 : t3.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,228990695992848),(667,229691962333094),(403,229026241153499),(527,228903678298645)]
theorem checked4 : t4.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,229175821120745),(713,230057704563667),(899,231788295138136),(481,228818951339075)]
theorem checked5 : t5.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,229421209490431),(703,229975167943550),(851,231316070269758),(1073,233562192597397)]
theorem checked6 : t6.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,234326575062653)]
theorem checked7 : t7.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r55 := by decide +kernel
theorem costs : ∀ p∈tbl,r55.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r55.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r55.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(341880469099837:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(36640878543227593823:ℚ)/15252187500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(29216755407731:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1815610565866929:ℚ)/3437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(43140502810684487:ℚ)/55781250000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(4797079485932889073:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(5381207505423549929:ℚ)/4270612500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3753331103046325939697:ℚ)/2491190625000000000 := by decide +kernel
theorem energy_read : energyWith r55 (readCost tbl)=(5003804640879819492068107:ℚ)/269048587500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r55.price≤(r55.fee:ℚ)/shortScale := by
  rw [priceWith_eq r55 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R55

theorem checked55 : r55.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R55.price
  · decide +kernel

def rows : List ShortBesselRow := [r48,r49,r50,r51,r52,r53,r54,r55]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked48,checked49,checked50,checked51,checked52,checked53,checked54,checked55,decide_true,Bool.true_and]
end G6
end Second.Early.ShortBesselRows
