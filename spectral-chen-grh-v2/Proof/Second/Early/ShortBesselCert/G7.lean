import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G7
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R56
def t0 : List (ℕ×ℕ) := [(1,681264767574136),(13,366552836166066),(17,344519795481563),(19,336008679016723)]
theorem checked0 : t0.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,322233614769313),(29,306935479554160),(31,302817379416515),(37,292495533457377)]
theorem checked1 : t1.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,232817376145761),(247,231452341285773),(323,229107030651053),(299,229648678259398)]
theorem checked2 : t2.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,228209742931614),(437,227967037231758),(377,228333388072437),(493,227926367754926)]
theorem checked3 : t3.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,228086505450821),(667,228783862323090),(403,228123876999931),(527,228000103153738)]
theorem checked4 : t4.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,228270496989269),(713,229147770937127),(899,230870202527773),(481,227916276164538)]
theorem checked5 : t5.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,228514524609134),(703,229065642365792),(851,230400152577243),(1073,232636106895324)]
theorem checked6 : t6.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,233397102381020)]
theorem checked7 : t7.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r56 := by decide +kernel
theorem costs : ∀ p∈tbl,r56.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r56.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r56.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(85158095946767:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(557461903561987243657:ℚ)/232942500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(21165216013251:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(61488194119518351:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(171882550575289019:ℚ)/223125000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(562135103384685311:ℚ)/556875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(696097147053915001:ℚ)/554625000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1246159587000043544761:ℚ)/830396875000000000 := by decide +kernel
theorem energy_read : energyWith r56 (readCost tbl)=(4984335000637268051935853:ℚ)/269048587500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r56.price≤(r56.fee:ℚ)/shortScale := by
  rw [priceWith_eq r56 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R56

theorem checked56 : r56.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R56.price
  · decide +kernel

namespace R57
def t0 : List (ℕ×ℕ) := [(1,678518760770942),(13,365055852066550),(17,343111277751180),(19,334634360545576)]
theorem checked0 : t0.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,320914673994085),(29,305678072419066),(31,301576541150223),(37,291296230070011)]
theorem checked1 : t1.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,231857457801704),(247,230497772744812),(323,228161495065032),(299,228701088233172)]
theorem checked2 : t2.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,227267477754349),(437,227025530456118),(377,227390693663053),(493,226984771278323)]
theorem checked3 : t3.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,227144015467471),(667,227838104030796),(403,227181899500983),(527,227058062363851)]
theorem checked4 : t4.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,227327110202815),(713,228200376857168),(899,229915241590579),(481,226974773490660)]
theorem checked5 : t5.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,227569996601394),(703,228118615508998),(851,229447239179446),(1073,231673513702886)]
theorem checked6 : t6.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,232431239596144)]
theorem checked7 : t7.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r57 := by decide +kernel
theorem costs : ∀ p∈tbl,r57.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r57.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r57.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(339259380385471:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(3053493102433179125179:ℚ)/1281183750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(28982182225213:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(15308629167283461:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(513518862222297247:ℚ)/669375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9516815794698993991:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(106755920820320847433:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(930754981465498209847:ℚ)/622797656250000000 := by decide +kernel
theorem energy_read : energyWith r57 (readCost tbl)=(4963836708086457700285223:ℚ)/269048587500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r57.price≤(r57.fee:ℚ)/shortScale := by
  rw [priceWith_eq r57 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R57

theorem checked57 : r57.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R57.price
  · decide +kernel

namespace R58
def t0 : List (ℕ×ℕ) := [(1,675510961270198),(13,363458840071004),(17,341611917536625),(19,333172694020754)]
theorem checked0 : t0.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,319513984491337),(29,304345065928278),(31,300261749144999),(37,290027085676920)]
theorem checked1 : t1.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,230853065250438),(247,229499573418657),(323,227174110090361),(299,227711171010876)]
theorem checked2 : t2.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,226284433074081),(437,226043797791929),(377,226407027463934),(493,226003495539588)]
theorem checked3 : t3.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,226162303964601),(667,226853813935885),(403,226199297814988),(527,226076621954872)]
theorem checked4 : t4.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,226344756077193),(713,227214664875760),(899,228922607624464),(481,225993484207933)]
theorem checked5 : t5.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,226586737447429),(703,227133226556823),(851,228456513298367),(1073,230673645709008)]
theorem checked6 : t6.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,231428232927548)]
theorem checked7 : t7.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r58 := by decide +kernel
theorem costs : ∀ p∈tbl,r58.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r58.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r58.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(337755480635099:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(28953934060254641951:ℚ)/12201750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(115426532625219:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(60969424943446347:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(113621627027386669:ℚ)/148750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(148057445241748489:ℚ)/147919921875000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(106294607428045621411:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(617823487409060252423:ℚ)/415198437500000000 := by decide +kernel
theorem energy_read : energyWith r58 (readCost tbl)=(4942276606189771140715463:ℚ)/269048587500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r58.price≤(r58.fee:ℚ)/shortScale := by
  rw [priceWith_eq r58 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R58

theorem checked58 : r58.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R58.price
  · decide +kernel

namespace R59
def t0 : List (ℕ×ℕ) := [(1,716610258220580),(13,383143135224175),(17,359599813553612),(19,350488003660623)]
theorem checked0 : t0.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,335715637426600),(29,319265451100227),(31,314827537519223),(37,303682150480568)]
theorem checked1 : t1.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,237610768164522),(247,235955769628972),(323,232957837006172),(299,233680670027038)]
theorem checked2 : t2.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,231634603656462),(437,231158246029628),(377,231837114028749),(493,230875832876005)]
theorem checked3 : t3.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,230823360205497),(667,231178029411422),(403,231484208969804),(527,230820906801195)]
theorem checked4 : t4.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,230884541573166),(713,231428822812873),(899,232783214301375),(481,230914183770202)]
theorem checked5 : t5.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,231010935540870),(703,231370375485471),(851,232396836407788),(1073,234293339573341)]
theorem checked6 : t6.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,234963315549403)]
theorem checked7 : t7.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r59 := by decide +kernel
theorem costs : ∀ p∈tbl,r59.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r59.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r59.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(35830512911029:ℚ)/50000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(266217923626239630967:ℚ)/106765312500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(118805384082261:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(920653873304793:ℚ)/1718750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(43638616148559703:ℚ)/55781250000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1935556414991608547:ℚ)/1893375000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1032568665940805329:ℚ)/813450000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(13013276398632834307:ℚ)/8590312500000000 := by decide +kernel
theorem energy_read : energyWith r59 (readCost tbl)=(511166725166749644759497:ℚ)/26904858750000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r59.price≤(r59.fee:ℚ)/shortScale := by
  rw [priceWith_eq r59 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R59

theorem checked59 : r59.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R59.price
  · decide +kernel

namespace R60
def t0 : List (ℕ×ℕ) := [(1,713549711777215),(13,381516775312218),(17,358074164053846),(19,349001317030272)]
theorem checked0 : t0.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,334292103194203),(29,317912222182971),(31,313493272494538),(37,302395507127499)]
theorem checked1 : t1.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,236606721140395),(247,234958856233458),(323,231973911788524),(299,232693600662646)]
theorem checked2 : t2.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,230656484881344),(437,230182261266829),(377,230858099211954),(493,229901169936799)]
theorem checked3 : t3.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,229849035230936),(667,230202401256873),(403,230506758889157),(527,229846545892708)]
theorem checked4 : t4.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,229910026860259),(713,230452202136941),(899,231801101164139),(481,229939332742244)]
theorem checked5 : t5.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,230035953922696),(703,230393987583646),(851,231416301704413),(1073,233305019113212)]
theorem checked6 : t6.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,233972229275686)]
theorem checked7 : t7.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r60 := by decide +kernel
theorem costs : ∀ p∈tbl,r60.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r60.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r60.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(142709942355443:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(2120711848238393044883:ℚ)/854122500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(47321344228079:ℚ)/171875000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(31170000973800999:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(347634656125860023:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9636927712290704993:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(53981049650004658897:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(25564121330349753471:ℚ)/16946875000000000 := by decide +kernel
theorem energy_read : energyWith r60 (readCost tbl)=(1454297218699062145828097:ℚ)/76871025000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r60.price≤(r60.fee:ℚ)/shortScale := by
  rw [priceWith_eq r60 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R60

theorem checked60 : r60.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R60.price
  · decide +kernel

namespace R61
def t0 : List (ℕ×ℕ) := [(1,710729659058616),(13,379991983372736),(17,356641748785075),(19,347604678178100)]
theorem checked0 : t0.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,332953492629360),(29,316638264426187),(31,312236761812403),(37,301182820386656)]
theorem checked1 : t1.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(221,235653337287513),(247,234011873930328),(323,231038413050849),(299,231755354511363)]
theorem checked2 : t2.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(391,229725929258004),(437,229253410671382),(377,229926799708394),(493,228973233685181)]
theorem checked3 : t3.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(551,228921111535463),(667,229272721487614),(403,229576750178299),(527,228918710905173)]
theorem checked4 : t4.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(589,228981740514027),(713,229521401577962),(899,230864473414544),(481,229011286954746)]
theorem checked5 : t5.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(629,229107046001728),(703,229463445725153),(851,230481316639529),(1073,232362036046292)]
theorem checked6 : t6.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(1147,233026446900851)]
theorem checked7 : t7.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7
theorem keys : tbl.map Prod.fst=neededCosts r61 := by decide +kernel
theorem costs : ∀ p∈tbl,r61.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r61.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r61.U=[13,17,19,23,29,31,37] := by decide +kernel
theorem price0 : readCost tbl 1=(88841207382327:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6336663608096474059493:ℚ)/2562367500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(235653337287513:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(15522168375826587:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(12365440445468591:ℚ)/15937500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9598028622939363047:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(107526180584905500749:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(129060189594693125519:ℚ)/85903125000000000 := by decide +kernel
theorem energy_read : energyWith r61 (readCost tbl)=(5069576572324010493384391:ℚ)/269048587500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37] <;> norm_num
theorem price : r61.price≤(r61.fee:ℚ)/shortScale := by
  rw [priceWith_eq r61 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R61

theorem checked61 : r61.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R61.price
  · decide +kernel

namespace R62
def t0 : List (ℕ×ℕ) := [(1,799264044023095),(13,422077621176882),(17,394969749384882),(19,384437242628240)]
theorem checked0 : t0.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,367302050527106),(29,348115292673992),(31,342916195967843),(37,329807366827138)]
theorem checked1 : t1.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,322651736515617),(43,319442608957701),(221,248237116610678),(247,245862530689801)]
theorem checked2 : t2.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,241236578710622),(299,242412653236684),(391,238843553744430),(437,237777553443554)]
theorem checked3 : t3.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,239244619760808),(493,236882731292017),(551,236289488054038),(667,235767745483954)]
theorem checked4 : t4.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,238530525703946),(527,236500811957130),(589,236037301551804),(713,235727811250994)]
theorem checked5 : t5.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,236130599478441),(481,237044003766484),(629,235862799548863),(703,235730292565697)]
theorem checked6 : t6.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,235961380001056),(1073,236973544914718),(1147,237404781054097),(533,236443799054714)]
theorem checked7 : t7.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,235733356440564),(779,235784131106385),(943,236314075100135),(1189,237662235358764)]
theorem checked8 : t8.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,238184895553931),(1517,239846221187727),(559,236228492005047),(731,235731188287664)]
theorem checked9 : t9.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,235864839763504),(989,236529819726793),(1247,238029562422496),(1333,238593438666109)]
theorem checked10 : t10.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,240359056073984),(1763,241555010553924)]
theorem checked11 : t11.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r62 := by decide +kernel
theorem costs : ∀ p∈tbl,r62.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r62.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r62.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(159852808804619:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6183691648280621697623:ℚ)/1825858125000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(124118558305339:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(65034670032925239:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(12014455363527461:ℚ)/14875000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(827003860862703967:ℚ)/788906250000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(923507894360631457:ℚ)/711768750000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(7498510035372782683:ℚ)/4865606689453125 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(1491443251642789270213:ℚ)/832769437500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(3323290113416875406791:ℚ)/1625883187500000000 := by decide +kernel
theorem energy_read : energyWith r62 (readCost tbl)=(55691172441744316432197637:ℚ)/1874547675000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r62.price≤(r62.fee:ℚ)/shortScale := by
  rw [priceWith_eq r62 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R62

theorem checked62 : r62.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R62.price
  · decide +kernel

namespace R63
def t0 : List (ℕ×ℕ) := [(1,794256307474380),(13,419374916219193),(17,392436151611648),(19,381969448641650)]
theorem checked0 : t0.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,364941422794407),(29,345874813047101),(31,340708298204999),(37,327681661446111)]
theorem checked1 : t1.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,320570918889027),(43,317381926621420),(221,246622386902021),(247,244262462037538)]
theorem checked2 : t2.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,239664820619866),(299,240833742461024),(391,237286175594518),(437,236226444583761)]
theorem checked3 : t3.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,237684854598264),(493,235336740638081),(551,234746723097278),(667,234227314176003)]
theorem checked4 : t4.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,236975001323326),(527,234956924352877),(589,234495803304432),(713,234187276506534)]
theorem checked5 : t5.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,234586203574958),(481,235497106197915),(629,234322072135317),(703,234189818341336)]
theorem checked6 : t6.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,234418376052467),(1073,235422734941307),(1147,235850817611097),(533,234900218063288)]
theorem checked7 : t7.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,234192908874732),(779,234242752459505),(943,234768233195916),(1189,236106409799632)]
theorem checked8 : t8.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,236625323255630),(1517,238274924399304),(559,234686042682690),(731,234190496584455)]
theorem checked9 : t9.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,234322681126967),(989,234982323623084),(1247,236471099630876),(1333,237030961510856)]
theorem checked10 : t10.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,238784176572647),(1763,239971819459755)]
theorem checked11 : t11.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r63 := by decide +kernel
theorem costs : ∀ p∈tbl,r63.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r63.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r63.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(39712815373719:ℚ)/50000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(208893682769799879917291:ℚ)/62079176250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(246622386902021:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(32305594348444971:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1074252014861650733:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9859271253605787337:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(55048587272756100823:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(953535113972953922611:ℚ)/622797656250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4445063565952892567561:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(66030885504051095038663:ℚ)/32517663750000000000 := by decide +kernel
theorem energy_read : energyWith r63 (readCost tbl)=(529090289456837663341503529:ℚ)/17925362142187500000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r63.price≤(r63.fee:ℚ)/shortScale := by
  rw [priceWith_eq r63 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R63

theorem checked63 : r63.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R63.price
  · decide +kernel

def rows : List ShortBesselRow := [r56,r57,r58,r59,r60,r61,r62,r63]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked56,checked57,checked58,checked59,checked60,checked61,checked62,checked63,decide_true,Bool.true_and]
end G7
end Second.Early.ShortBesselRows
