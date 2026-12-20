import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G10
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R80
def t0 : List (ℕ×ℕ) := [(1,1009293722724472),(13,520973537375562),(17,484882127035400),(19,470768102124980)]
theorem checked0 : t0.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,447673741809095),(29,421578976973650),(31,414456757993694),(37,396382927286249)]
theorem checked1 : t1.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,386436726888961),(43,381955070810719),(47,373809017666923),(53,363263379152620)]
theorem checked2 : t2.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,275044709380375),(247,270775763408320),(323,261837346443626),(299,264217974574396)]
theorem checked3 : t3.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,256587732490083),(437,253938390852994),(377,257520498630558),(493,251391680251837)]
theorem checked4 : t4.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,249332918302884),(667,246420758005023),(403,255838656776669),(527,250124399241208)]
theorem checked5 : t5.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,248228298387483),(713,245583250381030),(899,243357138618623),(481,251885156049706)]
theorem checked6 : t6.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,247232938914384),(703,245753084704469),(851,243790474064635),(1073,242338024687012)]
theorem checked7 : t7.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,242098679975392),(533,249919071686355),(697,245858115548307),(779,244609575924234)]
theorem checked8 : t8.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,243025660238132),(1189,242001480770881),(1271,241879162824882),(1517,241907506257533)]
theorem checked9 : t9.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,249086021091051),(731,245293261383941),(817,244149526775206),(989,242737070086516)]
theorem checked10 : t10.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,241906518915716),(1333,241837071666187),(1591,241999647312681),(1763,242315297058386)]
theorem checked11 : t11.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,247661521158959),(799,244359229108450),(893,243406987326097),(1081,242307524632163)]
theorem checked12 : t12.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,241830122990144),(1457,241857021523953),(1739,242264057378277),(1927,242714281494218)]
theorem checked13 : t13.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,242974381220331),(689,246001928026357),(901,243340781623897),(1007,242638543802287)]
theorem checked14 : t14.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,241947033166656),(1537,241929354448571),(1643,242081508290511),(1961,242806082522108)]
theorem checked15 : t15.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,243430860426476),(2279,243769536998692),(2491,244482294050493)]
theorem checked16 : t16.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r80 := by decide +kernel
theorem costs : ∀ p∈tbl,r80.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r80.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r80.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(126161715340559:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6646741045783202217763087:ℚ)/1365741877500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(200032515913:ℚ)/625000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(8889657223835229:ℚ)/14609375000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(194201209886781023:ℚ)/223125000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10516871397770653979:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(116488239145173935999:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1993352864870340297529:ℚ)/1245595312500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2304193344696015758719:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(2724379666130367187093:ℚ)/1300706550000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(17986586515703906917101001:ℚ)/7682298060937500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(693434748176463275039857:ℚ)/267895522125000000000 := by decide +kernel
theorem energy_read : energyWith r80 (readCost tbl)=(329806883796281740865031655163:ℚ)/7313547754012500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r80.price≤(r80.fee:ℚ)/shortScale := by
  rw [priceWith_eq r80 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R80

theorem checked80 : r80.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R80.price
  · decide +kernel

namespace R81
def t0 : List (ℕ×ℕ) := [(1,1005890134625712),(13,519175300674190),(17,483205335724573),(19,469138892909782)]
theorem checked0 : t0.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,446122494897817),(29,420115973342147),(31,413017866261365),(37,395005273610854)]
theorem checked1 : t1.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,385092802586232),(43,380626351171840),(47,372507944732817),(53,361998115185761)]
theorem checked2 : t2.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,274079365014328),(247,269824892859986),(323,260916710135686),(299,263289298165574)]
theorem checked3 : t3.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,255684777277157),(437,253044322472041),(377,256614407845554),(493,250506119274032)]
theorem checked4 : t4.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,248454198177508),(667,245551621891966),(403,254938217299986),(527,249243053963980)]
theorem checked5 : t5.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,247353229627619),(713,244716837589926),(899,242497807988940),(481,250997949949112)]
theorem checked6 : t6.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,246361144853336),(703,244886121367361),(851,242929793030237),(1073,241481729771608)]
theorem checked7 : t7.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,241243024015095),(533,249038408061107),(697,244990811271320),(779,243746297880842)]
theorem checked8 : t8.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,242167345649344),(1189,241146058066323),(1271,241023970243386),(1517,241051690261503)]
theorem checked9 : t9.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,248208118442637),(731,244427786318902),(817,243287713193110),(989,241879622433963)]
theorem checked10 : t10.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,241051287145171),(1333,240981885198520),(1591,241143367723712),(1763,241457608230120)]
theorem checked11 : t11.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,246788319142548),(799,243496749626237),(893,242547502472190),(1081,241451314298295)]
theorem checked12 : t12.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,240974894895636),(1457,241001501745358),(1739,241406588581019),(1927,241854931746919)]
theorem checked13 : t13.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,242113979156331),(689,245134156374868),(901,242481501527617),(1007,241781386914612)]
theorem checked14 : t14.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,241091727008454),(1537,241073423187313),(1643,241224846864508),(1961,241946359369283)]
theorem checked15 : t15.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,242568643964051),(2279,242905992398970),(2491,243615987127798)]
theorem checked16 : t16.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r81 := by decide +kernel
theorem costs : ∀ p∈tbl,r81.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r81.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r81.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(62868133414107:ℚ)/62500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(509514122233357211771981:ℚ)/105057067500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(34259920626791:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(35433683137004331:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1161107871870935977:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(476355464103527837:ℚ)/430312500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(234500148951298597:ℚ)/172550000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3972636864513497918807:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(8410462840723152029:ℚ)/4575656250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(13573773047067493570669:ℚ)/6503532750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(11948671021315502471375569:ℚ)/5121532040625000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(345491013227924947045477:ℚ)/133947761062500000000 := by decide +kernel
theorem energy_read : energyWith r81 (readCost tbl)=(1460668461645774031613990309:ℚ)/32504656684500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r81.price≤(r81.fee:ℚ)/shortScale := by
  rw [priceWith_eq r81 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R81

theorem checked81 : r81.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R81.price
  · decide +kernel

namespace R82
def t0 : List (ℕ×ℕ) := [(1,1002282126827662),(13,517303535193931),(17,481462529398378),(19,467446538041221)]
theorem checked0 : t0.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,444512716125293),(29,418599533450915),(31,411526908123002),(37,393578991078772)]
theorem checked1 : t1.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,383702118349629),(43,379251708650937),(47,371162462613712),(53,360690387426939)]
theorem checked2 : t2.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,273087550598921),(247,268848356696080),(323,259972147720723),(299,262336222781198)]
theorem checked3 : t3.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,254758976138246),(437,252127981400923),(377,255685274525112),(493,249598863818841)]
theorem checked4 : t4.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,247554279242776),(667,244662059608933),(403,254015091600853),(527,248340315625284)]
theorem checked5 : t5.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,246457242742991),(713,243830246294911),(899,241619078109775),(481,250088934737142)]
theorem checked6 : t6.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,245468697571217),(703,243998927986211),(851,242049539251115),(1073,240606551963397)]
theorem checked7 : t7.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,240368663629538),(533,248136401280792),(697,244103245435731),(779,242863153496851)]
theorem checked8 : t8.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,241289777624318),(1189,240272023685726),(1271,240150331718197),(1517,240177830571312)]
theorem checked9 : t9.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,247309078679420),(731,243542222547925),(817,242406193647499),(989,241003061930790)]
theorem checked10 : t10.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,240177562875496),(1333,240108366300833),(1591,240269143940048),(1763,240582177782220)]
theorem checked11 : t11.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,245894348246091),(799,242614489809358),(893,241668597545491),(1081,240576241372613)]
theorem checked12 : t12.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,240101386066386),(1457,240127851128585),(1739,240531352029338),(1927,240978003393868)]
theorem checked13 : t13.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,241236081224447),(689,244246080435672),(901,241602829070797),(1007,240905169201641)]
theorem checked14 : t14.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,240217872039606),(1537,240199475952113),(1643,240350306427881),(1961,241069088354767)]
theorem checked15 : t15.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,241689051769839),(2279,242025147269271),(2491,242732512595061)]
theorem checked16 : t16.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r82 := by decide +kernel
theorem costs : ∀ p∈tbl,r82.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r82.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r82.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(501141063413831:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1319955383291771567201467:ℚ)/273148375500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(273087550598921:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(17652712913276559:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1156903901538419611:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10441864607881384897:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1314285260985973069:ℚ)/970593750000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(329853616899557222687:ℚ)/207599218750000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(571934025421543152041:ℚ)/312288539062500000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(8452862928122919531409:ℚ)/4064707968750000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(12210628551958234111369:ℚ)/5252853375000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(430298247583689207127969:ℚ)/167434701328125000000 := by decide +kernel
theorem energy_read : energyWith r82 (readCost tbl)=(54576893127261492334999314727:ℚ)/1218924625668750000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r82.price≤(r82.fee:ℚ)/shortScale := by
  rw [priceWith_eq r82 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R82

theorem checked82 : r82.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R82.price
  · decide +kernel

namespace R83
def t0 : List (ℕ×ℕ) := [(1,1063474032983374),(13,547081839506231),(17,508764111334718),(19,493765230884285)]
theorem checked0 : t0.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,469202314445154),(29,441411453948846),(31,433818348411345),(37,414531586118750)]
theorem checked1 : t1.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,403905498492392),(43,399114264646572),(47,390399916299984),(53,379106813645937)]
theorem checked2 : t2.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,283654363727727),(247,278940617465357),(323,268994236284341),(299,271655716154417)]
theorem checked3 : t3.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,263080979301494),(437,260065388248401),(377,264136999989355),(493,257137916722934)]
theorem checked4 : t4.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,254742602288285),(667,251284287319068),(403,262230919815342),(527,255667167724086)]
theorem checked5 : t5.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,253442805063714),(713,250265399122386),(899,247444828578105),(481,257707849381608)]
theorem checked6 : t6.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,252259927806292),(703,250473254791936),(851,248013926315786),(1073,246008228443947)]
theorem checked7 : t7.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,245619361605986),(533,255427798973709),(697,250601461592664),(779,249058171703755)]
theorem checked8 : t8.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,246997574317465),(1189,245443275855729),(1271,245177851729306),(1517,244846124191923)]
theorem checked9 : t9.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,254453102585178),(731,249908808524795),(817,248475829802495),(989,246595827554969)]
theorem checked10 : t10.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,245245694354301),(1333,245036061962004),(1591,244846076081183),(1763,244969665330313)]
theorem checked11 : t11.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,252770792025688),(799,248742445117817),(893,247511083919720),(1081,245960865279682)]
theorem checked12 : t12.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,244983231433032),(1457,244875305333584),(1739,244943552074672),(1927,245209406322849)]
theorem checked13 : t13.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,245386913553322),(689,250776610506855),(901,247423036926834),(1007,246455028732010)]
theorem checked14 : t14.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,245334876917034),(1537,244842423244577),(1643,244866797004219),(1961,245270662744263)]
theorem checked15 : t15.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,245721152767475),(2279,245981811545803),(2491,246553581179930)]
theorem checked16 : t16.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r83 := by decide +kernel
theorem costs : ∀ p∈tbl,r83.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r83.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r83.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(531737016491687:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(12745656827245239927881:ℚ)/2501358750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(283654363727727:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(73164222547356207:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(170771356042881217:ℚ)/191250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10754163779671893853:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(19820430920795276203:ℚ)/14235375000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(676658401891473431769:ℚ)/415198437500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(20021863365893932253:ℚ)/10676531250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(11528261644032100992967:ℚ)/5419610625000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(1216173399786704476938581:ℚ)/512153204062500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(877829708538102475343369:ℚ)/334869402656250000000 := by decide +kernel
theorem energy_read : energyWith r83 (readCost tbl)=(37673713341196460645776570733:ℚ)/812616417112500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r83.price≤(r83.fee:ℚ)/shortScale := by
  rw [priceWith_eq r83 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R83

theorem checked83 : r83.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R83.price
  · decide +kernel

namespace R84
def t0 : List (ℕ×ℕ) := [(1,1123112412665319),(13,575890077822243),(17,535077989554542),(19,519084583314837)]
theorem checked0 : t0.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,492866751353440),(29,463157163246130),(31,455029830542408),(37,434363649290834)]
theorem checked1 : t1.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,422962119765276),(43,417817234489945),(47,408452724270796),(53,396302494221900)]
theorem checked2 : t2.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,385934229571813),(61,382802035404444),(221,292394731867087),(247,287147752690093)]
theorem checked3 : t3.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,275984656464522),(299,278986393578987),(391,269263186808986),(437,265798819900501)]
theorem checked4 : t4.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,270469780936624),(493,262402518237740),(551,259590719499099),(667,255451923898433)]
theorem checked5 : t5.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,268289593567703),(527,260680221941613),(589,258048426442010),(713,254205660461829)]
theorem checked6 : t6.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,250634395949561),(481,263066787098456),(629,256631862526633),(703,254461239838140)]
theorem checked7 : t7.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,251375728432331),(1073,248664867838626),(1147,248083822776512),(533,260398695620788)]
theorem checked8 : t8.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,254618520660835),(779,252704544037262),(943,250039863077396),(1189,247806043496525)]
theorem checked9 : t9.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,247355580170249),(1517,246554809125666),(559,259248351051213),(731,253765393047735)]
theorem checked10 : t10.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,251967789761660),(989,249493798999725),(1247,247475847689281),(1333,247084432524281)]
theorem checked11 : t11.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,246433801358916),(1763,246304132130082),(611,257245354987204),(799,252306312403159)]
theorem checked12 : t12.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,250721492027234),(1081,248595867286871),(1363,246971942748206),(1457,246688220415104)]
theorem checked13 : t13.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,246311252522730),(1927,246332498237259),(2021,246399839363154),(689,254832961717362)]
theorem checked14 : t14.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,250605699226669),(1007,249298989689504),(1219,247627970616654),(1537,246517623301141)]
theorem checked15 : t15.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,246374089919505),(1961,246353056782873),(2173,246570312048914),(2279,246725977263666)]
theorem checked16 : t16.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,247107012267247),(767,252955315028745),(1003,249341415686099),(1121,248273862769293)]
theorem checked17 : t17.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,246993527278054),(1711,246323712132078),(1829,246300282868657),(2183,246583823767552)]
theorem checked18 : t18.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,246968547990078),(2537,247199695483364),(2773,247717951551537),(3127,248590967038880)]
theorem checked19 : t19.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,252423271714224),(1037,248995830186414),(1159,248000894065275),(1403,246839122800069)]
theorem checked20 : t20.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,246302846781161),(1891,246315799748558),(2257,246691502745623),(2501,247126893474509)]
theorem checked21 : t21.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,247380861190117),(2867,247940587829063),(3233,248867292266636),(3599,249853158256374)]
theorem checked22 : t22.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r84 := by decide +kernel
theorem costs : ∀ p∈tbl,r84.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r84.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r84.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(1123112412665319:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(144341605812730780664315167:ℚ)/23553794533500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(292394731867087:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(75194921266479459:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1224378157194337151:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(365679303043512461:ℚ)/315562500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(121066920678833755559:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(124858054878920452147:ℚ)/75490625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4744604690504163659173:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(2690490928547858015809:ℚ)/1250679375000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(73673300056565481519131197:ℚ)/30729192243750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(5528778590006416676287:ℚ)/2092933766601562500 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(184741703710596265720481:ℚ)/63914028750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(20074449974781462349662017:ℚ)/6379152686156250000000 := by decide +kernel
theorem energy_read : energyWith r84 (readCost tbl)=(203381891595431052021459266705449:ℚ)/3279394812899205000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r84.price≤(r84.fee:ℚ)/shortScale := by
  rw [priceWith_eq r84 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R84

theorem checked84 : r84.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R84.price
  · decide +kernel

namespace R85
def t0 : List (ℕ×ℕ) := [(1,1119464440288269),(13,573965323544254),(17,533285562092479),(19,517344137105019)]
theorem checked0 : t0.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,491211666517147),(29,461599027028015),(31,453498254967289),(37,432899686414991)]
theorem checked1 : t1.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,421535503326137),(43,416407480533475),(47,407073678441399),(53,394963320854999)]
theorem checked2 : t2.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,384629106097883),(61,381507202580088),(221,291397461110627),(247,286167736475091)]
theorem checked3 : t3.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,275041290617307),(299,278033183016005),(391,268341822627646),(437,264888763425736)]
theorem checked4 : t4.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,269544472493639),(493,261503515879406),(551,258700836293887),(667,254575381620827)]
theorem checked5 : t5.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,267371409911043),(527,259786809481969),(589,257163528365370),(713,253333106969280)]
theorem checked6 : t6.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,249773141822166),(481,262165625681611),(629,255751529700572),(703,253587869753394)]
theorem checked7 : t7.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,250512150774540),(1073,247809683062572),(1147,247230379776692),(533,259506195666798)]
theorem checked8 : t8.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,253744647671841),(779,251836768916578),(943,249180459876977),(1189,246953419333768)]
theorem checked9 : t9.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,246504255332311),(1517,245705593729806),(559,258359575645720),(731,252894244327335)]
theorem checked10 : t10.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,251102346414897),(989,248636083375970),(1247,246624180246396),(1333,246233864179638)]
theorem checked11 : t11.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,245584832730017),(1763,245455249557650),(611,256363046789477),(799,251439798936219)]
theorem checked12 : t12.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,249859965742174),(1081,247740891015722),(1363,246121679680601),(1457,245838691019966)]
theorem checked13 : t13.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,245462393126971),(1927,245483211486118),(2021,245550158624674),(689,253958402604461)]
theorem checked14 : t14.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,249744534718310),(1007,248441872614805),(1219,246775865027090),(1537,245668489047350)]
theorem checked15 : t15.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,245525213152253),(1961,245503639555430),(2173,245719799974322),(2279,245874770211693)]
theorem checked16 : t16.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,246254199217312),(767,252086744010818),(1003,248484168432691),(1121,247419853877052)]
theorem checked17 : t17.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,246143206119092),(1711,245474866483866),(1829,245451286286870),(2183,245733249792402)]
theorem checked18 : t18.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,246116308254147),(2537,246346503257701),(2773,246862684887633),(3127,247732307210888)]
theorem checked19 : t19.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,251556388003681),(1037,248139640243051),(1159,247147696640622),(1403,245989211088822)]
theorem checked20 : t20.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,245453956832188),(1891,245466635060692),(2257,245840446685460),(2501,246273998809561)]
theorem checked21 : t21.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,246526936130707),(2867,247084446666103),(3233,248007574355157),(3599,248989704729266)]
theorem checked22 : t22.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r85 := by decide +kernel
theorem costs : ∀ p∈tbl,r85.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r85.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r85.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(1119464440288269:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(20152225617833033842819439:ℚ)/3299561734218750000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(291397461110627:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(74938094785621809:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(610094975176332013:ℚ)/669375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(607377172885620799:ℚ)/525937500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(3351437315260575367:ℚ)/2372562500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(85545172007920426723:ℚ)/51899804687500000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(472829963433943006361:ℚ)/249830831250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(7745804141545239421917:ℚ)/3613073750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(36709904691759590486265947:ℚ)/15364596121875000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(3526234065254253412026839:ℚ)/1339477610625000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(8591572247464992526973:ℚ)/2982654675000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(40010503846679963938554539:ℚ)/12758305372312500000000 := by decide +kernel
theorem energy_read : energyWith r85 (readCost tbl)=(1013438886602811700902698842098797:ℚ)/16396974064496025000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r85.price≤(r85.fee:ℚ)/shortScale := by
  rw [priceWith_eq r85 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R85

theorem checked85 : r85.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R85.price
  · decide +kernel

namespace R86
def t0 : List (ℕ×ℕ) := [(1,1115255518636708),(13,571828458134320),(17,531301734284387),(19,515420232346322)]
theorem checked0 : t0.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,489385934430684),(29,459884456552162),(31,451814078268462),(37,431292765801688)]
theorem checked1 : t1.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,419971187382862),(43,414862385778263),(47,405563563126432),(53,393498578978057)]
theorem checked2 : t2.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,383203073248902),(61,380092861791978),(221,290320388757399),(247,285110244145384)]
theorem checked3 : t3.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,274025478595083),(299,277006159102377),(391,267351132927033),(437,263911034940814)]
theorem checked4 : t4.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,268549270902183),(493,260538506311805),(551,257746369516899),(667,253636465385638)]
theorem checked5 : t5.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,266384361642730),(527,258828255986595),(589,256214850992483),(713,252398884437896)]
theorem checked6 : t6.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,248852420886143),(481,261198127304520),(629,254808175075780),(703,252652684097672)]
theorem checked7 : t7.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,249588618484713),(1073,246896471917666),(1147,246319403330401),(533,258548697959112)]
theorem checked8 : t8.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,252808869469890),(779,250908210180005),(943,248261998498883),(1189,246043516671410)]
theorem checked9 : t9.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,245596105205078),(1517,244800637764415),(559,257406393579992),(731,251961681648821)]
theorem checked10 : t10.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,250176572788502),(989,247719702243568),(1247,245715560527153),(1333,245326779024697)]
theorem checked11 : t11.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,244680387751845),(1763,244551422264295),(611,255417386267168),(799,250512745109001)]
theorem checked12 : t12.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,248938914187815),(1081,246827944592456),(1363,245215039713227),(1457,244933188176992)]
theorem checked13 : t13.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,244558520946398),(1927,244579400559878),(2021,244646164231434),(689,253021816685470)]
theorem checked14 : t14.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,248823922736194),(1007,247526234988360),(1219,245866653219634),(1537,244763688021325)]
theorem checked15 : t15.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,244621032077982),(1961,244599776626905),(2173,244815275866430),(2279,244969737182996)]
theorem checked16 : t16.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,245347883051507),(767,251157238173744),(1003,247568368815254),(1121,246508145049966)]
theorem checked17 : t17.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,245236480538427),(1711,244570926296279),(1829,244547523153319),(2183,244828682130057)]
theorem checked18 : t18.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,245210462412422),(2537,245439870472312),(2773,245954263659490),(3127,246820833490442)]
theorem checked19 : t19.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,250628892071669),(1037,247225161349272),(1159,246237040324105),(1403,245083100342037)]
theorem checked20 : t20.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,244550138896863),(1891,244562860049444),(2257,244935527513963),(2501,245367614836341)]
theorem checked21 : t21.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,245619681180912),(2867,246175250598662),(3233,247095128209260),(3599,248073773705110)]
theorem checked22 : t22.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r86 := by decide +kernel
theorem costs : ∀ p∈tbl,r86.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r86.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r86.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(278813879659177:ℚ)/250000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(9315903834850689937126918213:ℚ)/1530996644677500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(26392762614309:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(18665311533544449:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(16884508405174819:ℚ)/18593750000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(435697859483162153:ℚ)/378675000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(3434476129638863533:ℚ)/2440350000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(81820553376120246697:ℚ)/49823812500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(658863007354966021:ℚ)/349413750000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(69455319821160259588871:ℚ)/32517663750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(73149294657301851337491679:ℚ)/30729192243750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(3513245364872233992149683:ℚ)/1339477610625000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(8714864601063464247401:ℚ)/3036639375000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(13287728145461491423806437:ℚ)/4252768457437500000000 := by decide +kernel
theorem energy_read : energyWith r86 (readCost tbl)=(504846919097605138541488627044499:ℚ)/8198487032248012500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r86.price≤(r86.fee:ℚ)/shortScale := by
  rw [priceWith_eq r86 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R86

theorem checked86 : r86.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R86.price
  · decide +kernel

namespace R87
def t0 : List (ℕ×ℕ) := [(1,1111498710759999),(13,569873240752565),(17,529482908357485),(19,513654922018899)]
theorem checked0 : t0.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,487708431048013),(29,458306570867515),(31,450263464934498),(37,429811540162804)]
theorem checked1 : t1.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,418528266632628),(43,413436755293659),(47,404169412050808),(53,392145287342395)]
theorem checked2 : t2.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,381884661966687),(61,378784989994094),(221,289317011775143),(247,284124531124271)]
theorem checked3 : t3.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,273077314652187),(299,276047903870792),(391,266425542671275),(437,262997062346617)]
theorem checked4 : t4.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,267619631205833),(493,259635906391813),(551,256853167703454),(667,252757053397447)]
theorem checked5 : t5.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,265462037750194),(527,257931414871329),(589,255326795168770),(713,251523609684149)]
theorem checked6 : t6.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,247988932048930),(481,260293304631397),(629,253924838555425),(703,251776561647146)]
theorem checked7 : t7.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,248722694821485),(1073,246039396583703),(1147,245464194113921),(533,257652797528528)]
theorem checked8 : t8.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,251932225152343),(779,250037904804759),(943,247400455687279),(1189,245189192211586)]
theorem checked9 : t9.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,244743200317435),(1517,243950149734409),(559,256514334729298),(731,251087866141742)]
theorem checked10 : t10.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,249308699232374),(989,246859940177678),(1247,244862278921176),(1333,244474714984676)]
theorem checked11 : t11.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,243830226606351),(1763,243701516424538),(611,254532006829902),(799,249643754865891)]
theorem checked12 : t12.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,248075139731891),(1081,245971091750948),(1363,244363319950831),(1457,244082317425843)]
theorem checked13 : t13.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,243708615944055),(1927,243729233685639),(2021,243795678783957),(689,252144460600150)]
theorem checked14 : t14.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,247960527977725),(1007,246667106344674),(1219,245012892560047),(1537,243913303270814)]
theorem checked15 : t15.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,243771016310472),(1961,243749507066591),(2173,243964072363878),(2279,244117912152569)]
theorem checked16 : t16.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,244494587321680),(767,250286103888992),(1003,246709102316470),(1121,245652327504536)]
theorem checked17 : t17.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,244384694974403),(1711,243721008485081),(1829,243697562826942),(2183,243977423839490)]
theorem checked18 : t18.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,244357695641219),(2537,244586223114952),(2773,245098674493420),(3127,245962027225577)]
theorem checked19 : t19.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,249759515738303),(1037,246367016126866),(1159,245382095839774),(1403,244231782236536)]
theorem checked20 : t20.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,243700231205923),(1891,243712785145665),(2257,244083838574904),(2501,244514243531290)]
theorem checked21 : t21.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,244765350941990),(2867,245318836123313),(3233,246235312148091),(3599,247210375890893)]
theorem checked22 : t22.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r87 := by decide +kernel
theorem costs : ∀ p∈tbl,r87.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r87.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r87.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(1111498710759999:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(2320984004232328142838720923:ℚ)/382749161169375000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(26301546525013:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(4376648072697957:ℚ)/6875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(242295308468653081:ℚ)/267750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(3618236144806561297:ℚ)/3155625000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(119790012903605200687:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(5096047749591506021:ℚ)/3113988281250000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4694523697550644554053:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(11535706438702378017821:ℚ)/5419610625000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(5607330780930036572032721:ℚ)/2363784018750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(1750520677373298056714827:ℚ)/669738805312500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(109673844147816242314651:ℚ)/38348417250000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(79449265206687551197505377:ℚ)/25516610744625000000000 := by decide +kernel
theorem energy_read : energyWith r87 (readCost tbl)=(52958055688430191753031692176709:ℚ)/862998634973475000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r87.price≤(r87.fee:ℚ)/shortScale := by
  rw [priceWith_eq r87 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R87

theorem checked87 : r87.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R87.price
  · decide +kernel

def rows : List ShortBesselRow := [r80,r81,r82,r83,r84,r85,r86,r87]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked80,checked81,checked82,checked83,checked84,checked85,checked86,checked87,decide_true,Bool.true_and]
end G10
end Second.Early.ShortBesselRows
