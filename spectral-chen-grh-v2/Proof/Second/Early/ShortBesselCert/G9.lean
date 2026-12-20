import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G9
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R72
def t0 : List (ℕ×ℕ) := [(1,866599590175930),(13,452780333585981),(17,422704682657911),(19,410987492464635)]
theorem checked0 : t0.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,391878877022260),(29,370400348760863),(31,364562346690148),(37,349802006171360)]
theorem checked1 : t1.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,341716766673363),(43,338083375770213),(221,254855762328838),(247,251834626079784)]
theorem checked2 : t2.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,245731598175389),(299,247321040530717),(391,242355492710871),(437,240742725825084)]
theorem checked3 : t3.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,242939856271774),(493,239275875133879),(551,238173651402814),(667,236818344437002)]
theorem checked4 : t4.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,241892027821428),(527,238586641978301),(589,237624714110472),(713,236499262803710)]
theorem checked5 : t5.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,235977790901276),(481,239552323506167),(629,237163935956406),(703,236560362428306)]
theorem checked6 : t6.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,236021019334870),(1073,236161658036119),(1147,236354506997784),(533,238478096273595)]
theorem checked7 : t7.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,236599130034731),(779,236194254450790),(943,235979396257112),(1189,236485642724499)]
theorem checked8 : t8.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,236778126233632),(1517,237853828416231),(559,238047984321715),(731,236399823538517)]
theorem checked9 : t9.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,236084863518005),(989,236016732850280),(1247,236688051139061),(1333,237025486088332)]
theorem checked10 : t10.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,238215064093816),(1763,239092717734130)]
theorem checked11 : t11.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r72 := by decide +kernel
theorem costs : ∀ p∈tbl,r72.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r72.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r72.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(86659959017593:ℚ)/100000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(88002234371303383696381:ℚ)/24388247812500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(11584352833129:ℚ)/39062500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1509869215452777:ℚ)/2656250000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(183077992826284961:ℚ)/223125000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(417461441830812397:ℚ)/394453125000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(55773732882596450779:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(68701351570813994737:ℚ)/44485546875000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(74508171316766832157:ℚ)/41638471875000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(5099044493983997865007:ℚ)/2501358750000000000 := by decide +kernel
theorem energy_read : energyWith r72 (readCost tbl)=(23169001103596524379211959:ℚ)/758745487500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r72.price≤(r72.fee:ℚ)/shortScale := by
  rw [priceWith_eq r72 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R72

theorem checked72 : r72.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R72.price
  · decide +kernel

namespace R73
def t0 : List (ℕ×ℕ) := [(1,912541174392681),(13,474665311668408),(17,442592231831392),(19,430076293125832)]
theorem checked0 : t0.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,409635517285170),(29,386607641845040),(31,380337316537078),(37,364458749925968)]
theorem checked1 : t1.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,355743664375370),(43,351822727052071),(47,344706234078007),(53,335515233783730)]
theorem checked2 : t2.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,260431661308541),(247,256971509726793),(323,249866384840906),(299,251736122030851)]
theorem checked3 : t3.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,245824279531479),(437,243841544869560),(377,246532747520662),(493,241988046746819)]
theorem checked4 : t4.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,240542201210841),(667,238625123968217),(403,245258986791666),(527,241091290909794)]
theorem checked5 : t5.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,239793122500925),(713,238118228523356),(899,236976251997817),(481,242342308030213)]
theorem checked6 : t6.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,239139421134644),(703,238218752960490),(851,237161907188564),(1073,236719156224499)]
theorem checked7 : t7.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,236752879765173),(533,240947960770988),(697,238281537551004),(779,237570380195842)]
theorem checked8 : t8.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,236856035761597),(1189,236799785402793),(1271,236938953888560),(1517,237625677521827)]
theorem checked9 : t9.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,240372904009716),(731,237949657286911),(817,237333357846694),(989,236773970101865)]
theorem checked10 : t10.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,236892322768346),(1333,237079090616593),(1591,237886504198766),(1763,238553768872597)]
theorem checked11 : t11.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,239418076570968),(799,237439262272550),(893,236996166054007),(1081,236719448470307)]
theorem checked12 : t12.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,237156020902792),(1457,237429464326683),(1739,238456513482574),(1927,239244507205196)]
theorem checked13 : t13.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,239656016167470),(689,238368230448612),(901,236969810962550),(1007,236752607411899)]
theorem checked14 : t14.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,236843907949789),(1537,237694269525739),(1643,238080268748833),(1961,239392295286150)]
theorem checked15 : t15.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,240336712706187),(2279,240818579260039),(2491,241790291201870)]
theorem checked16 : t16.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r73 := by decide +kernel
theorem costs : ∀ p∈tbl,r73.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r73.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r73.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(912541174392681:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1523967189218176384026797:ℚ)/341435469375000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(260431661308541:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(3980795094830391:ℚ)/6875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(61945226834310623:ℚ)/74375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(844096677756565219:ℚ)/788906250000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(112552279091913408877:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3870573293057701252523:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(7916647652266916097:ℚ)/4406187500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(3323841244141788912713:ℚ)/1625883187500000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(70397163634383672504453443:ℚ)/30729192243750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(15463810206997403712841:ℚ)/6088534593750000000 := by decide +kernel
theorem energy_read : energyWith r73 (readCost tbl)=(628365644291726200832563189289:ℚ)/14627095508025000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r73.price≤(r73.fee:ℚ)/shortScale := by
  rw [priceWith_eq r73 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R73

theorem checked73 : r73.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R73.price
  · decide +kernel

namespace R74
def t0 : List (ℕ×ℕ) := [(1,968332747859545),(13,501749349524247),(17,467407882859979),(19,453991774685314)]
theorem checked0 : t0.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,432059153844033),(29,407312160597331),(31,400565403800345),(37,383461553719521)]
theorem checked1 : t1.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,374060994617426),(43,369828283837906),(47,362140069989053),(53,352198379469701)]
theorem checked2 : t2.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,269966459180919),(247,266077266794526),(323,258006792230151),(299,260144477456672)]
theorem checked3 : t3.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,253335042195122),(437,251007125675205),(377,254160057245656),(493,248796692211124)]
theorem checked4 : t4.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,247037130154020),(667,244614909466292),(403,252674401996826),(527,247710065357164)]
theorem checked5 : t5.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,246106941406208),(713,243941446940092),(899,242258331136826),(481,249222460592509)]
theorem checked6 : t6.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,245279844776473),(703,244076834814306),(851,242566881799423),(1073,241626191988578)]
theorem checked7 : t7.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,241526745153967),(533,247535030683843),(697,244160884327912),(779,243180083429067)]
theorem checked8 : t8.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,242033661056911),(1189,241503657016675),(1271,241516344193654),(1517,241887881616335)]
theorem checked9 : t9.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,246828247674616),(731,243711874839352),(817,242831718181917),(989,241849829322874)]
theorem checked10 : t10.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,241505430154312),(1333,241568757153691),(1591,242068778834241),(1763,242570635711006)]
theorem checked11 : t11.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,245634509973372),(799,242989399302887),(893,242293073763741),(1081,241611433199861)]
theorem checked12 : t12.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,241605429378212),(1457,241761002936840),(1739,242494930785069),(1927,243125456047953)]
theorem checked13 : t13.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,243466942645822),(689,244276346287238),(901,242246979600014),(1007,241790534432994)]
theorem checked14 : t14.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,241500019869669),(1537,241934288873819),(1643,242209720804752),(1961,243247309363706)]
theorem checked15 : t15.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,244044635305296),(2279,244461177326348),(2491,245315719914588)]
theorem checked16 : t16.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r74 := by decide +kernel
theorem costs : ∀ p∈tbl,r74.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r74.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r74.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(193666549571909:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(583823358645009001534109:ℚ)/124158352500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(269966459180919:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(3180787617801861:ℚ)/5312500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1149755855260290097:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(325352140179616169:ℚ)/295839843750000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(28876142417397705653:ℚ)/21353062500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1981342248853272804833:ℚ)/1245595312500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(88234733335848243107:ℚ)/48044390625000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(33940903362118249486003:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(2243660884723379860188677:ℚ)/960287257617187500000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(3464942372677026340887089:ℚ)/1339477610625000000000 := by decide +kernel
theorem energy_read : energyWith r74 (readCost tbl)=(649422451635808944707620731559:ℚ)/14627095508025000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r74.price≤(r74.fee:ℚ)/shortScale := by
  rw [priceWith_eq r74 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R74

theorem checked74 : r74.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R74.price
  · decide +kernel

namespace R75
def t0 : List (ℕ×ℕ) := [(1,964389826536014),(13,499734352754843),(17,465532928120303),(19,452171471458980)]
theorem checked0 : t0.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,430328126406310),(29,405681766520515),(31,398962428007026),(37,381928054933324)]
theorem checked1 : t1.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,372565663072550),(43,368350133480693),(47,360693121062153),(53,350791766295889)]
theorem checked2 : t2.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,268893348217896),(247,265019966646048),(323,256982359212658),(299,259111328632777)]
theorem checked3 : t3.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,252329695887968),(437,250011319446324),(377,253151335404277),(493,247809973005862)]
theorem checked4 : t4.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,246057674153152),(667,243645527910963),(403,251671760581917),(527,246727827647152)]
theorem checked5 : t5.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,245131340749670),(713,242974894066663),(899,241298982688966),(481,248233988332862)]
theorem checked6 : t6.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,244307685064426),(703,243109711809763),(851,241606186812896),(1073,240669737876737)]
theorem checked7 : t7.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,240570828351593),(533,246553515993289),(697,243193407788545),(779,242216755525837)]
theorem checked8 : t8.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,241075309506571),(1189,240547908226375),(1271,240560685796569),(1517,240931117242123)]
theorem checked9 : t9.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,245849656304430),(731,242746290739043),(817,241869880655458),(989,240892311398101)]
theorem checked10 : t10.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,240549774954999),(1333,240612990599049),(1591,241111394742080),(1763,241611470438810)]
theorem checked11 : t11.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,244660873021106),(799,242026885685839),(893,241333572611103),(1081,240655053614516)]
theorem checked12 : t12.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,240649563769216),(1457,240804658592648),(1739,241536037931112),(1927,242164270268419)]
theorem checked13 : t13.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,242504498441311),(689,243308384558295),(901,241287681117616),(1007,240833291024658)]
theorem checked14 : t14.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,240544338233988),(1537,240977367367548),(1643,241251843473171),(1961,242285675565972)]
theorem checked15 : t15.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,243080045523793),(2279,243495030873198),(2491,244346361951392)]
theorem checked16 : t16.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r75 := by decide +kernel
theorem costs : ∀ p∈tbl,r75.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r75.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r75.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(482194913268007:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(18275270937733969282961:ℚ)/3902119650000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(33611668527237:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(8712420864160917:ℚ)/14609375000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(572596183617170039:ℚ)/669375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10369980616883463029:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(115046704739485753351:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(986746527745894790843:ℚ)/622797656250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(351541347271102061573:ℚ)/192177562500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(11268846382352641388633:ℚ)/5419610625000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(35756508010285593781636003:ℚ)/15364596121875000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(383470602827009611631677:ℚ)/148830845625000000000 := by decide +kernel
theorem energy_read : energyWith r75 (readCost tbl)=(323419854067460305803686922097:ℚ)/7313547754012500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r75.price≤(r75.fee:ℚ)/shortScale := by
  rw [priceWith_eq r75 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R75

theorem checked75 : r75.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R75.price
  · decide +kernel

namespace R76
def t0 : List (ℕ×ℕ) := [(1,961276243228985),(13,498048467450352),(17,463956926457405),(19,450638548847665)]
theorem checked0 : t0.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,428865806123612),(29,404299362144419),(31,397601855852448),(37,380622912040557)]
theorem checked1 : t1.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,371291032785203),(43,367089252334853),(47,359457229483609),(53,349588217538186)]
theorem checked2 : t2.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,267957661586853),(247,264096851214607),(323,256085180185631),(299,258207305629031)]
theorem checked3 : t3.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,251447373089619),(437,249136323855581),(377,252266401681687),(493,246941861395796)]
theorem checked4 : t4.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,245194965578122),(667,242790060960805),(403,250791523611728),(527,245863062884504)]
theorem checked5 : t5.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,244271447969213),(713,242121369097186),(899,240449962074933),(481,247364557815414)]
theorem checked6 : t6.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,243450262690084),(703,242255800250331),(851,240756407204490),(1073,239821921546413)]
theorem checked7 : t7.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,239722989510306),(533,245689287403944),(697,242339255183252),(779,241365355971797)]
theorem checked8 : t8.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,240226799095169),(1189,239699952285400),(1271,239712321761920),(1517,240080506532441)]
theorem checked9 : t9.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,244987582944509),(731,241893416063921),(817,241019415385779),(989,240044172077831)]
theorem checked10 : t10.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,239701552652237),(1333,239764185868208),(1591,240259900185477),(1763,240757683953801)]
theorem checked11 : t11.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,243802395810978),(799,241176001405289),(893,240484469340931),(1081,239807247427392)]
theorem checked12 : t12.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,239800511141829),(1457,239954705631148),(1739,240682587543716),(1927,241308082749997)]
theorem checked13 : t13.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,241646871434348),(689,242453899592588),(901,240438687324143),(1007,239985256840894)]
theorem checked14 : t14.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,239696258643799),(1537,240126525132936),(1643,240399687178423),(1961,241428971734090)]
theorem checked15 : t15.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,242220026515774),(2279,242633311988557),(2491,243481202215399)]
theorem checked16 : t16.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r76 := by decide +kernel
theorem costs : ∀ p∈tbl,r76.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r76.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r76.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(192255248645797:ℚ)/200000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6374563646413874551090751:ℚ)/1365741877500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(267957661586853:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(4085665805792661:ℚ)/6875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(380396629560008413:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10333645778714101097:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(3474033538843637879:ℚ)/2588250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(45208208504144602229:ℚ)/28634375000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(325282544973776961193:ℚ)/178450593750000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(33687479609234270274827:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(41893541508979993368069:ℚ)/18065368750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(573175862925840095658251:ℚ)/223246268437500000000 := by decide +kernel
theorem energy_read : energyWith r76 (readCost tbl)=(71621357852160122492041405519:ℚ)/1625232834225000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r76.price≤(r76.fee:ℚ)/shortScale := by
  rw [priceWith_eq r76 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R76

theorem checked76 : r76.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R76.price
  · decide +kernel

namespace R77
def t0 : List (ℕ×ℕ) := [(1,957488325344016),(13,496104855090103),(17,462147792634052),(19,448881911651824)]
theorem checked0 : t0.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,427194943677357),(29,402725214030748),(31,396054063094665),(37,379141911722956)]
theorem checked1 : t1.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,369846730106058),(43,365661470428472),(47,358059451398950),(53,348229230091158)]
theorem checked2 : t2.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,266919437960069),(247,263073823929823),(323,255093726447597),(299,257207481926284)]
theorem checked3 : t3.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,250474237840463),(437,248172336571972),(377,251290028119690),(493,245986579766522)]
theorem checked4 : t4.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,244246634115989),(667,241851348850192),(403,249820982769852),(527,244912070685747)]
theorem checked5 : t5.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,243326801375992),(713,241185350337253),(899,239520766534558),(481,246407597460727)]
theorem checked6 : t6.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,242508901356467),(703,241319239034655),(851,239825943229198),(1073,238895417137229)]
theorem checked7 : t7.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,238796964337618),(533,244738986924701),(697,241402357484608),(779,240432400562013)]
theorem checked8 : t8.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,239298538352519),(1189,238774067864214),(1271,238786484529359),(1517,239153493233642)]
theorem checked9 : t9.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,244040078188681),(731,240958318504714),(817,240087871697090),(989,239116688437824)]
theorem checked10 : t10.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,238775730003659),(1333,238838215349052),(1591,239332258910232),(1763,239828258304421)]
theorem checked11 : t11.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,242859624549299),(799,240243817705385),(893,239555130235817),(1081,238880810586818)]
theorem checked12 : t12.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,238874431430819),(1457,239028122813898),(1739,239753433607298),(1927,240376649414130)]
theorem checked13 : t13.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,240714192284555),(689,241516539978062),(901,239509538739991),(1007,239058027692835)]
theorem checked14 : t14.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,238770424126382),(1537,239199351994339),(1643,239471549541179),(1961,240497094552696)]
theorem checked15 : t15.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,241285228441125),(2279,241696979521590),(2491,242541709668222)]
theorem checked16 : t16.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r77 := by decide +kernel
theorem costs : ∀ p∈tbl,r77.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r77.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r77.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(59843020334001:ℚ)/62500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(3174870105312029059846343:ℚ)/682870938750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(266919437960069:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(69187338121608909:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(284193206741481397:ℚ)/334687500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10293672549036828659:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(16314252294490946083:ℚ)/12201750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3917910904208344501369:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(1512119279128046274409:ℚ)/832769437500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(33557326337776780834091:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(17746414718470839868768759:ℚ)/7682298060937500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(29532542612442660340289:ℚ)/11547220781250000000 := by decide +kernel
theorem energy_read : energyWith r77 (readCost tbl)=(160523453908533392772441556789:ℚ)/3656773877006250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r77.price≤(r77.fee:ℚ)/shortScale := by
  rw [priceWith_eq r77 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R77

theorem checked77 : r77.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R77.price
  · decide +kernel

namespace R78
def t0 : List (ℕ×ℕ) := [(1,1016051696750336),(13,524567339043767),(17,488234942997513),(19,474026449891166)]
theorem checked0 : t0.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,450777246080673),(29,424507132709363),(31,417336985676490),(37,399141401878522)]
theorem checked1 : t1.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,389128124431378),(43,384616227415230),(47,376415181419067),(53,365798303980830)]
theorem checked2 : t2.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,276982766808489),(247,272685038717622),(323,263686539079370),(299,266083137847034)]
theorem checked3 : t3.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,258401831173814),(437,255734871230899),(377,259340817468334),(493,253171314498325)]
theorem checked4 : t4.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,251099027288311),(667,248167971119607),(403,257647766225772),(527,251895695758144)]
theorem checked5 : t5.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,249987199062489),(713,247325113231261),(899,245085179354266),(481,253668046012756)]
theorem checked6 : t6.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,248985383795626),(703,247496028165557),(851,245521133486032),(1073,244060264184191)]
theorem checked7 : t7.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,243819745700827),(533,251689020837522),(697,247601728478646),(779,246345298562658)]
theorem checked8 : t8.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,244751741028775),(1189,243722136695094),(1271,243599464730510),(1517,243629343795566)]
theorem checked9 : t9.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,250850515485539),(731,247033285029342),(817,245882390739698),(989,244461489508512)]
theorem checked10 : t10.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,243626868692204),(1333,243557438072490),(1591,243722491583112),(1763,244041133957056)]
theorem checked11 : t11.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,249416740511292),(799,246093391950762),(893,245135326447644),(1081,244029606500328)]
theorem checked12 : t12.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,243550608756977),(1457,243578199836374),(1739,243989430745637),(1927,244443594180158)]
theorem checked13 : t13.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,244705882162775),(689,247746459012818),(901,245068724634508),(1007,244362409313126)]
theorem checked14 : t14.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,243667495525466),(1537,243651444314400),(1643,243805170395198),(1961,244536172630335)]
theorem checked15 : t15.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,245166119094265),(2279,245507537688704),(2491,246225981818592)]
theorem checked16 : t16.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r78 := by decide +kernel
theorem costs : ∀ p∈tbl,r78.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r78.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r78.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(3968951940431:ℚ)/3906250000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(669288505483337712493481:ℚ)/136574187750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(276982766808489:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(7161910338535581:ℚ)/11687500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1173442624119872779:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(529566606606973369:ℚ)/473343750000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(431300331687830681:ℚ)/314015625000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1003748070721833834983:ℚ)/622797656250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(103135841165162391667:ℚ)/55517962500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(1371868728036733517093:ℚ)/650353275000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(14491581088920930227475233:ℚ)/6145838448750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(24248929573666897448483:ℚ)/9301927851562500000 := by decide +kernel
theorem energy_read : energyWith r78 (readCost tbl)=(166064046956209711949612371393:ℚ)/3656773877006250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r78.price≤(r78.fee:ℚ)/shortScale := by
  rw [priceWith_eq r78 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R78

theorem checked78 : r78.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R78.price
  · decide +kernel

namespace R79
def t0 : List (ℕ×ℕ) := [(1,1012812437283081),(13,522821787786941),(17,486604755375797),(19,472441535325088)]
theorem checked0 : t0.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,449266597238464),(29,423080668463078),(31,415933546585039),(37,397796481910542)]
theorem checked1 : t1.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,387815460479131),(43,383318109336121),(47,375143520398328),(53,364560926105018)]
theorem checked2 : t2.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(221,276032825697272),(247,271748936701216),(323,262779286838109),(299,265168223864417)]
theorem checked3 : t3.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(391,257511388049465),(437,254852846625721),(377,258447398412538),(493,252297319795750)]
theorem checked4 : t4.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(551,250231459034228),(667,247309328804472),(403,256759708812877),(527,251025665382579)]
theorem checked5 : t5.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(589,249123045012133),(713,246468979383502),(899,244235434978976),(481,252792501320327)]
theorem checked6 : t6.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(629,248124278693982),(703,246639388665294),(851,244670195467226),(1073,243213077941236)]
theorem checked7 : t7.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(1147,242973028745585),(533,250819630309756),(697,246744775440652),(779,245492025315612)]
theorem checked8 : t8.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(943,243902879611619),(1189,242875563711598),(1271,242752960235993),(1517,242781810327699)]
theorem checked9 : t9.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(559,249983712747382),(731,246178010449061),(817,245030439470073),(989,243613365452284)]
theorem checked10 : t10.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1247,242780370698326),(1333,242710827285931),(1591,242874390734328),(1763,243191407343152)]
theorem checked11 : t11.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(611,248554326263058),(799,245240841002772),(893,244285446751075),(1081,243182485672406)]
theorem checked12 : t12.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1363,242703904654709),(1457,242731052254382),(1739,243139952526026),(1927,243592026497678)]
theorem checked13 : t13.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(2021,243853168380925),(689,246889075696285),(901,244219024533513),(1007,243514527733857)]
theorem checked14 : t14.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1219,242820978105609),(1537,242803766822107),(1643,242956618839573),(1961,243684196891796)]
theorem checked15 : t15.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(2173,244311451528334),(2279,244651452576400),(2491,245366971699385)]
theorem checked16 : t16.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16
theorem keys : tbl.map Prod.fst=neededCosts r79 := by decide +kernel
theorem costs : ∀ p∈tbl,r79.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r79.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r79.U=[13,17,19,23,29,31,37,41,43,47,53] := by decide +kernel
theorem price0 : readCost tbl 1=(1012812437283081:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(238228944466736327213357:ℚ)/48776495625000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(34504103212159:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1049602534077861:ℚ)/1718750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(233880179254750667:ℚ)/267750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(32983630104106783:ℚ)/29583984375000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(116908135703318055947:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1333695764163529864233:ℚ)/830396875000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2312509786396286805703:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(34177699231784578858309:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(36103106223433384553713949:ℚ)/15364596121875000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(22595473375614743509063:ℚ)/8697906562500000000 := by decide +kernel
theorem energy_read : energyWith r79 (readCost tbl)=(132396364964418678505235231669:ℚ)/2925419101605000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53] <;> norm_num
theorem price : r79.price≤(r79.fee:ℚ)/shortScale := by
  rw [priceWith_eq r79 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R79

theorem checked79 : r79.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R79.price
  · decide +kernel

def rows : List ShortBesselRow := [r72,r73,r74,r75,r76,r77,r78,r79]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked72,checked73,checked74,checked75,checked76,checked77,checked78,checked79,decide_true,Bool.true_and]
end G9
end Second.Early.ShortBesselRows
