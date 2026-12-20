import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G8
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R64
def t0 : List (ℕ×ℕ) := [(1,790905156787250),(13,417618495911414),(17,390793556626869),(19,380371056892587)]
theorem checked0 : t0.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,363414919398811),(29,344428770648074),(31,339284052891398),(37,326312365106199)]
theorem checked1 : t1.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,319231612183466),(43,316056068582561),(221,245595119950660),(247,243245200626871)]
theorem checked2 : t2.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,238667108237437),(299,239831049835558),(391,236298636449902),(437,235243468310827)]
theorem checked3 : t3.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,236695605190826),(493,234357627428631),(551,233770209173808),(667,233253200943493)]
theorem checked4 : t4.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,235988799134350),(527,233979478500198),(589,233520418151729),(713,233213411296926)]
theorem checked5 : t5.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,233610954347273),(481,234517293214840),(629,233347492123094),(703,233215925394236)]
theorem checked6 : t6.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,233443760735212),(1073,234444209523475),(1147,234870587016132),(533,233923022783976)]
theorem checked7 : t7.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,233218992632119),(779,233268763007926),(943,233792282246349),(1189,235125156505672)]
theorem checked8 : t8.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,235641986124371),(1517,237284921461026),(559,233709799664221),(731,233216648161401)]
theorem checked9 : t9.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,233348415790844),(989,234005537026076),(1247,235488382724775),(1333,236045990096424)]
theorem checked10 : t10.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,237792107642782),(1763,238974922639635)]
theorem checked11 : t11.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r64 := by decide +kernel
theorem costs : ∀ p∈tbl,r64.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r64.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r64.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(3163620627149:ℚ)/4000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(183057636064585378332851:ℚ)/54629675100000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(12279755997533:ℚ)/42968750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(64342160371969269:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1069780816819035227:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9818253502091929957:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(109639232121972244379:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1899140412882362815219:ℚ)/1245595312500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2213292253455527717593:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(210757754217657871087:ℚ)/104223281250000000 := by decide +kernel
theorem energy_read : energyWith r64 (readCost tbl)=(1053769511893976337629661101:ℚ)/35850724284375000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r64.price≤(r64.fee:ℚ)/shortScale := by
  rw [priceWith_eq r64 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R64

theorem checked64 : r64.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R64.price
  · decide +kernel

namespace R65
def t0 : List (ℕ×ℕ) := [(1,787962916082351),(13,416029404544162),(17,389303808001557),(19,378919966941480)]
theorem checked0 : t0.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,362026790106267),(29,343111231895904),(31,337985657433844),(37,325062262150006)]
theorem checked1 : t1.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,318007883661376),(43,314844170918002),(221,244645233987693),(247,242303924380541)]
theorem checked2 : t2.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,237742452399045),(299,238902195738511),(391,235382417381672),(437,234330924670810)]
theorem checked3 : t3.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,235777986123620),(493,233448081366512),(551,232862548704901),(667,232346893242447)]
theorem checked4 : t4.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,235073667122864),(527,233071162380337),(589,232613495779889),(713,232307035885887)]
theorem checked5 : t5.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,232702284111633),(481,233607216334061),(629,232441016321723),(703,232309587033304)]
theorem checked6 : t6.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,232535914836801),(1073,233531748542221),(1147,233956264384531),(533,233014885819184)]
theorem checked7 : t7.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,232312670833625),(779,232361882137912),(943,232882756611272),(1189,234209734919460)]
theorem checked8 : t8.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,234724353916387),(1517,236360374830581),(559,232802323338364),(731,232310177866913)]
theorem checked9 : t9.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,232441071264240),(989,233095033548207),(1247,234571405070446),(1333,235126644395861)]
theorem checked10 : t10.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,236865448772614),(1763,238043364315361)]
theorem checked11 : t11.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r65 := by decide +kernel
theorem costs : ∀ p∈tbl,r65.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r65.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r65.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(787962916082351:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(506550258246767426031049:ℚ)/151749097500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(22240475817063:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(2563721340321879:ℚ)/4675000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(133204234877381999:ℚ)/167343750000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(4890072265120048577:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(3033705787600234441:ℚ)/2372562500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(945878760828487070909:ℚ)/622797656250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(69989924324522374111:ℚ)/39655687500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(16375131308566304666771:ℚ)/8129415937500000000 := by decide +kernel
theorem energy_read : energyWith r65 (readCost tbl)=(8397624640823041296987832691:ℚ)/286805794275000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r65.price≤(r65.fee:ℚ)/shortScale := by
  rw [priceWith_eq r65 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R65

theorem checked65 : r65.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R65.price
  · decide +kernel

namespace R66
def t0 : List (ℕ×ℕ) := [(1,785458921914490),(13,414618768727112),(17,387976982975190),(19,377625855726186)]
theorem checked0 : t0.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,360786068946044),(29,341930522286304),(31,336821247210245),(37,323939011725414)]
theorem checked1 : t1.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,316907134166533),(43,313753518946371),(221,243777390541211),(247,241443191625053)]
theorem checked2 : t2.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,236895191680005),(299,238051577956676),(391,234541723503336),(437,233492949149326)]
theorem checked3 : t3.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,234936226596343),(493,232612168721686),(551,232027749574990),(667,231512310066954)]
theorem checked4 : t4.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,234233790911852),(527,232236006645300),(589,231779011456480),(713,231472041423809)]
theorem checked5 : t5.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,231863999007161),(481,232770955458781),(629,231606589546561),(703,231474700174109)]
theorem checked6 : t6.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,231698663039681),(1073,232689104538535),(1147,233111584374935),(533,232179831957059)]
theorem checked7 : t7.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,231477843927697),(779,231525966434879),(943,232043447040311),(1189,233363870556662)]
theorem checked8 : t8.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,233876136089451),(1517,235504956715459),(559,231967614391072),(731,231474966845040)]
theorem checked9 : t9.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,231604486627734),(989,232254589283196),(1247,233723880598622),(1333,234276623092207)]
theorem checked10 : t10.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,236007863395227),(1763,237180790699512)]
theorem checked11 : t11.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r66 := by decide +kernel
theorem costs : ∀ p∈tbl,r66.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r66.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r66.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(78545892191449:ℚ)/100000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1135827017561022166958209:ℚ)/341435469375000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(243777390541211:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1161181748566233:ℚ)/2125000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(176971727020242341:ℚ)/223125000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(286621005399146243:ℚ)/278437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1280253734359196207:ℚ)/1004850000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3769906005761440085687:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4393477703716287131371:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(65264259563979330461143:ℚ)/32517663750000000000 := by decide +kernel
theorem energy_read : energyWith r66 (readCost tbl)=(4184009667633247460415361291:ℚ)/143402897137500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r66.price≤(r66.fee:ℚ)/shortScale := by
  rw [priceWith_eq r66 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R66

theorem checked66 : r66.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R66.price
  · decide +kernel

namespace R67
def t0 : List (ℕ×ℕ) := [(1,778115123063234),(13,410552261110040),(17,384157173803547),(19,373902218715859)]
theorem checked0 : t0.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,357219252357144),(29,338539790899672),(31,333478310972712),(37,320716719150017)]
theorem checked1 : t1.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,313750767611779),(43,310626732278226),(221,241304295055677),(247,238991214459935)]
theorem checked2 : t2.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,234483544523022),(299,235629822460744),(391,232150081683456),(437,231109777866211)]
theorem checked3 : t3.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,232541306402056),(493,230235641022666),(551,229655084711720),(667,229141415283245)]
theorem checked4 : t4.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,231844677857713),(527,229862051139874),(589,229407650714752),(713,229100370177379)]
theorem checked5 : t5.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,229484302198182),(481,230393280614888),(629,229235789533581),(703,229103252068280)]
theorem checked6 : t6.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,229321593656107),(1073,230298000098972),(1147,230715057379452),(533,229806236727975)]
theorem checked7 : t7.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,229106515928707),(779,229152190062392),(943,229661105863725),(1189,230964172663307)]
theorem checked8 : t8.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,231470109432168),(1517,233079411233561),(559,229595294883786),(731,229102825495819)]
theorem checked9 : t9.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,229229081731409),(989,229869287768784),(1247,231319721855202),(1333,231865726512121)]
theorem checked10 : t10.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,233576410727700),(1763,234735702713979)]
theorem checked11 : t11.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r67 := by decide +kernel
theorem costs : ∀ p∈tbl,r67.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r67.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r67.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(389057561531617:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(899669781621414497255897:ℚ)/273148375500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(241304295055677:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(63215641829130129:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(16682669376106537:ℚ)/21250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(9645529086121882337:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(11967566914782547553:ℚ)/9490250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3731258538354352040767:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4348378998251346744307:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(2691407192182017291341:ℚ)/1354902656250000000 := by decide +kernel
theorem energy_read : energyWith r67 (readCost tbl)=(2070880369360855466157836993:ℚ)/71701448568750000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r67.price≤(r67.fee:ℚ)/shortScale := by
  rw [priceWith_eq r67 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R67

theorem checked67 : r67.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R67.price
  · decide +kernel

namespace R68
def t0 : List (ℕ×ℕ) := [(1,825539929490889),(13,433429908872859),(17,405091426712305),(19,394065508958304)]
theorem checked0 : t0.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,376105261237894),(29,355954815485586),(31,350485883741328),(37,336676944570249)]
theorem checked1 : t1.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,329125462454910),(43,325735221603453),(221,249238952364622),(247,246567974702193)]
theorem checked2 : t2.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,241258250847799),(299,242626672879661),(391,238404389191432),(437,237079849385455)]
theorem checked3 : t3.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,238891758944366),(493,235912677889771),(551,235075381612621),(667,234150121706710)]
theorem checked4 : t4.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,238020393441598),(527,235383605021261),(589,234680108318315),(713,233973905471767)]
theorem checked5 : t5.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,233920877210581),(481,236128947060168),(629,234366984230324),(703,234005055212183)]
theorem checked6 : t6.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,233857088690647),(1073,234434001666633),(1147,234744849394322),(533,235301856553411)]
theorem checked7 : t7.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,234025567409719),(779,233852897470977),(943,234013764043355),(1189,234938260107169)]
theorem checked8 : t8.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,235343755187556),(1517,236704092749352),(559,234983253974570),(731,233926932042259)]
theorem checked9 : t9.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,233839873607948),(989,234140335960711),(1247,235221702112608),(1333,235669881814682)]
theorem checked10 : t10.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,237138286689176),(1763,238168076946004)]
theorem checked11 : t11.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r68 := by decide +kernel
theorem costs : ∀ p∈tbl,r68.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r68.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r68.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(825539929490889:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(525877664853104703937129:ℚ)/151749097500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(11329043289301:ℚ)/39062500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(65132765696705523:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1079935352073664277:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(299419724084016649:ℚ)/286875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(55087340901199523579:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(158685935841016836047:ℚ)/103799609375000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(170461718130854801659:ℚ)/96088781250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(534779110510169887991:ℚ)/264371250000000000 := by decide +kernel
theorem energy_read : energyWith r68 (readCost tbl)=(778243345969450677321491923:ℚ)/26073254025000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r68.price≤(r68.fee:ℚ)/shortScale := by
  rw [priceWith_eq r68 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R68

theorem checked68 : r68.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R68.price
  · decide +kernel

namespace R69
def t0 : List (ℕ×ℕ) := [(1,822403473815626),(13,431767856266259),(17,403536867325224),(19,392552800512358)]
theorem checked0 : t0.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,374660755626147),(29,354586873231946),(31,349138728494150),(37,335382288696261)]
theorem checked1 : t1.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,327859523017525),(43,324482175823310),(221,248276720901975),(247,245615851684928)]
theorem checked2 : t2.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,240326167188340),(299,241689434461166),(391,237483018100825),(437,236163421213306)]
theorem checked3 : t3.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,237968563299753),(493,235000575741644),(551,234166349956497),(667,233244391455485)]
theorem checked4 : t4.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,237100457969168),(527,234473447860914),(589,233772507174392),(713,233068762947384)]
theorem checked5 : t5.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,233015623605925),(481,235216046371964),(629,233460498945613),(703,233099811964449)]
theorem checked6 : t6.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,232952155377189),(1073,233526530728277),(1147,233836090040631),(533,234391998561817)]
theorem checked7 : t7.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,233120256845051),(779,232948100500196),(943,233108087678785),(1189,234028706555160)]
theorem checked8 : t8.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,234432548261108),(1517,235787401702699),(559,234074557250829),(731,233021936475035)]
theorem checked9 : t9.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,232935062031523),(989,233234107254607),(1247,234310991492046),(1333,234757353184870)]
theorem checked10 : t10.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,236219856947537),(1763,237245537024513)]
theorem checked11 : t11.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r69 := by decide +kernel
theorem costs : ∀ p∈tbl,r69.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r69.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r69.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(411201736907813:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(4714717958942409744822773:ℚ)/1365741877500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(9931068836079:ℚ)/34375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(47706760328181:ℚ)/85937500000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(107576211030617759:ℚ)/133875000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(149131016909459093:ℚ)/143437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(7839184657112805533:ℚ)/6100875000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(3793727554653335060221:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(9618415392982390831:ℚ)/5442937500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(10920537424031117986183:ℚ)/5419610625000000000 := by decide +kernel
theorem energy_read : energyWith r69 (readCost tbl)=(710638299713983394564332513:ℚ)/23900482856250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r69.price≤(r69.fee:ℚ)/shortScale := by
  rw [priceWith_eq r69 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R69

theorem checked69 : r69.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R69.price
  · decide +kernel

namespace R70
def t0 : List (ℕ×ℕ) := [(1,819255727301789),(13,430105980431166),(17,401982941012713),(19,391040891709230)]
theorem checked0 : t0.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,373217308503029),(29,353220262600224),(31,347792976080810),(37,334089210442640)]
theorem checked1 : t1.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,326595254031229),(43,323230841612519),(221,247317174147815),(247,244666465575382)]
theorem checked2 : t2.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,239396946325974),(299,240755022499423),(391,236564600626592),(437,235250000364531)]
theorem checked3 : t3.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,237048303814317),(493,234091540040656),(551,233260440252975),(667,232341880994068)]
theorem checked4 : t4.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,236183490638915),(527,233566390310215),(589,232868061757975),(713,232166875183222)]
theorem checked5 : t5.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,232113749944989),(481,234306199963682),(629,232557203053231),(703,232197816033266)]
theorem checked6 : t6.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,232050571843637),(1073,232622539366409),(1147,232930848786017),(533,233485245844072)]
theorem checked7 : t7.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,232218189089597),(779,232046605415384),(943,232205817804721),(1189,233122692100975)]
theorem checked8 : t8.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,233524919797844),(1517,234874396272968),(559,233168989747152),(731,232120208857105)]
theorem checked9 : t9.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,232033578038826),(989,232331311763219),(1247,233403848025738),(1333,233848431472032)]
theorem checked10 : t10.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,235305142352487),(1763,236326776897062)]
theorem checked11 : t11.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r70 := by decide +kernel
theorem costs : ∀ p∈tbl,r70.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r70.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r70.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(819255727301789:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(782758601548337041616873:ℚ)/227623646250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(49463434829563:ℚ)/171875000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(32315184883852569:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1071602077502827357:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(3268190821203583069:ℚ)/3155625000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1041180695649559979:ℚ)/813450000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(171774830821258834411:ℚ)/113235937500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(258692053472491663039:ℚ)/146959312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(21756529813856969806981:ℚ)/10839221250000000000 := by decide +kernel
theorem energy_read : energyWith r70 (readCost tbl)=(8494721534917261813825553267:ℚ)/286805794275000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r70.price≤(r70.fee:ℚ)/shortScale := by
  rw [priceWith_eq r70 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R70

theorem checked70 : r70.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R70.price
  · decide +kernel

namespace R71
def t0 : List (ℕ×ℕ) := [(1,871097646494436),(13,455255737203241),(17,425025230593027),(19,413247473330624)]
theorem checked0 : t0.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,394039811807896),(29,372449571422466),(31,366581139666567),(37,351743747468116)]
theorem checked1 : t1.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,343616236499558),(43,339963835751832),(221,256300939563520),(247,253264304982604)]
theorem checked2 : t2.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(323,247130352031279),(299,248727781496007),(391,243737538648464),(437,242116985776696)]
theorem checked3 : t3.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(377,244324761292857),(493,240643248459091),(551,239536060384565),(667,238175211866498)]
theorem checked4 : t4.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(403,243271819071813),(527,239950881668359),(589,238984767279860),(713,237855052749201)]
theorem checked5 : t5.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(899,237333115524607),(481,240920975262282),(629,238522112740345),(703,237916344469130)]
theorem checked6 : t6.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(851,237376005660424),(1073,237519885510156),(1147,237714522456490),(533,239841850844422)]
theorem checked7 : t7.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(697,237955238065649),(779,237549275247360),(943,237335235319434),(1189,237846775045676)]
theorem checked8 : t8.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1271,238141607364010),(1517,239225231902594),(559,239409845158058),(731,237755321309447)]
theorem checked9 : t9.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(817,237439775975997),(989,237373285035165),(1247,238050824417319),(1333,238390861553446)]
theorem checked10 : t10.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1591,239589005229311),(1763,240472689369578)]
theorem checked11 : t11.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11
theorem keys : tbl.map Prod.fst=neededCosts r71 := by decide +kernel
theorem costs : ∀ p∈tbl,r71.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r71.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r71.U=[13,17,19,23,29,31,37,41,43] := by decide +kernel
theorem price0 : readCost tbl 1=(217774411623609:ℚ)/250000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1651775851098803369196067:ℚ)/455247292500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(800940436136:ℚ)/2685546875 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(4175742977548773:ℚ)/7304687500000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(552364293692693207:ℚ)/669375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(10076343693054584527:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(112185967571928386377:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(64489067816428362577:ℚ)/41519843750000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(32115502457615766863:ℚ)/17845059375000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(11111450889212569172311:ℚ)/5419610625000000000 := by decide +kernel
theorem energy_read : energyWith r71 (readCost tbl)=(58715128094694958950484199:ℚ)/1912038628500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43] <;> norm_num
theorem price : r71.price≤(r71.fee:ℚ)/shortScale := by
  rw [priceWith_eq r71 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R71

theorem checked71 : r71.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R71.price
  · decide +kernel

def rows : List ShortBesselRow := [r64,r65,r66,r67,r68,r69,r70,r71]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked64,checked65,checked66,checked67,checked68,checked69,checked70,checked71,decide_true,Bool.true_and]
end G8
end Second.Early.ShortBesselRows
