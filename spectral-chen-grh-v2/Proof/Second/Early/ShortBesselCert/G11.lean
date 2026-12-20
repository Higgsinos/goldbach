import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G11
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R88
def t0 : List (ℕ×ℕ) := [(1,1179440585965882),(13,603040655589423),(17,559914492295575),(19,543000794636421)]
theorem checked0 : t0.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,515254676181280),(29,483778236764181),(31,475159972468510),(37,453228288052192)]
theorem checked1 : t1.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,441116743718935),(43,435648388771755),(47,425689777207082),(53,412757490291327)]
theorem checked2 : t2.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,401710652303922),(61,398371233817670),(221,301215902094762),(247,295493084073709)]
theorem checked3 : t3.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,283247185477495),(299,286551300059682),(391,275808917170766),(437,271947465753904)]
theorem checked4 : t4.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,277148894470966),(493,268137102724271),(551,264958175469801),(667,260221084573711)]
theorem checked5 : t5.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,274725950111582),(527,266192987056567),(589,263202446282127),(713,258775367484650)]
theorem checked6 : t6.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,254547404200880),(481,268884621854607),(629,261580435671032),(703,259072790018082)]
theorem checked7 : t7.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,255439147212141),(1073,252113540212121),(1147,251365472434053),(533,265874309624420)]
theorem checked8 : t8.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,259255567622473),(779,257016818264404),(943,253824384283948),(1189,250999407042789)]
theorem checked9 : t9.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,250388477627577),(1517,249182046492155),(559,264569253091984),(731,258261760237718)]
theorem checked10 : t10.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,256144978942282),(989,253152536335946),(1247,250554184356506),(1333,250005291496598)]
theorem checked11 : t11.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,248956698162195),(1763,248608961280114),(611,262284125101976),(799,256546393316659)]
theorem checked12 : t12.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,254652691653889),(1081,252025722926960),(1363,249841170403297),(1457,249405460427178)]
theorem checked13 : t13.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,248644665859203),(1927,248455759484348),(2021,248428637565623),(689,259504472662802)]
theorem checked14 : t14.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,254512680735680),(1007,252910683885152),(1219,250760885646185),(1537,249115964628135)]
theorem checked15 : t15.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,248827671493618),(1961,248441407401778),(2173,248458912391760),(2279,248524843306342)]
theorem checked16 : t16.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,248743181190195),(767,257312132922698),(1003,252963463055391),(1121,251612449439185)]
theorem checked17 : t17.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,249872953266674),(1711,248691187605630),(1829,248529268439379),(2183,248463693207594)]
theorem checked18 : t18.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,248657669372383),(2537,248803172477668),(2773,249166220962429),(3127,249839141271435)]
theorem checked19 : t19.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,256684748910868),(1037,252531645606251),(1159,251256866045834),(1403,249641931815407)]
theorem checked20 : t20.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,248600615852016),(1891,248476992860751),(2257,248508495348637),(2501,248755881905400)]
theorem checked21 : t21.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,248925451115186),(2867,249332250482884),(3233,250061843159686),(3599,250880636677330)]
theorem checked22 : t22.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r88 := by decide +kernel
theorem costs : ∀ p∈tbl,r88.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r88.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r88.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(589720292982941:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(408127912995821445851862833:ℚ)/63791526861562500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(150607951047381:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(15456038966596011:ℚ)/23375000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(313718903955831709:ℚ)/334687500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(5603405244180905401:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(123470616375430368731:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(95258773222485681761:ℚ)/56617968750000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(1605964228538073492107:ℚ)/832769437500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(1108641694219678612417:ℚ)/508088496093750000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(2870096194648599545872723:ℚ)/1181892009375000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(596383668493325658610397:ℚ)/223246268437500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(87062305686300535137571:ℚ)/29826546750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(13505060511284033194468843:ℚ)/4252768457437500000000 := by decide +kernel
theorem energy_read : energyWith r88 (readCost tbl)=(8009849823941295010578595429597:ℚ)/126130569726892500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r88.price≤(r88.fee:ℚ)/shortScale := by
  rw [priceWith_eq r88 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R88

theorem checked88 : r88.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R88.price
  · decide +kernel

namespace R89
def t0 : List (ℕ×ℕ) := [(1,1175169173779432),(13,600867240238686),(17,557897297737231),(19,541044843539499)]
theorem checked0 : t0.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,513399162250143),(29,482036619288457),(31,473449531923592),(37,451597171180760)]
theorem checked1 : t1.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,439529423415685),(43,434080840518069),(47,424158233268562),(53,411272695556867)]
theorem checked2 : t2.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,400265785729046),(61,396938436450316),(221,300134109139880),(247,294431966634062)]
theorem checked3 : t3.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,282230319286072),(299,285522492626791),(391,274818940074772),(437,270971452917755)]
theorem checked4 : t4.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,276154072542747),(493,267174874526691),(551,264007452916141),(667,259287520647202)]
theorem checked5 : t5.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,273739888935550),(527,265237794605646),(589,262258081073246),(713,257847044854296)]
theorem checked6 : t6.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,253634430862270),(481,267919688894034),(629,260641945827632),(703,258143388884585)]
theorem checked7 : t7.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,254522932951642),(1073,251209428817852),(1147,250464092363809),(533,264920270664915)]
theorem checked8 : t8.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,258325503768940),(779,256094875300627),(943,252914040637540),(1189,250099365599558)]
theorem checked9 : t9.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,249490674383759),(1517,248288691528162),(559,263619938602486),(731,257335300340513)]
theorem checked10 : t10.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,255226201007273),(989,252244638212495),(1247,249655773421891),(1333,249108895718979)]
theorem checked11 : t11.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,248064183303876),(1763,247717761319510),(611,261343086015123),(799,255626157927130)]
theorem checked12 : t12.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,253739335531970),(1081,251121931921452),(1363,248945378618160),(1457,248511276916798)]
theorem checked13 : t13.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,247753328874297),(1927,247565166672945),(2021,247538172573247),(689,258573506395318)]
theorem checked14 : t14.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,253599833646015),(1007,252003666644695),(1219,249861717350925),(1537,248222855468621)]
theorem checked15 : t15.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,247935640754502),(1961,247550877308070),(2173,247568384905110),(2279,247634109372148)]
theorem checked16 : t16.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,247851719751048),(767,256389118236452),(1003,252056253554086),(1121,250710167051342)]
theorem checked17 : t17.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,248977044451408),(1711,247799673118914),(1829,247638378240993),(2183,247573151476371)]
theorem checked18 : t18.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,247766496365842),(2537,247911507237587),(2773,248273308543290),(3127,248943888843704)]
theorem checked19 : t19.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,255764011262669),(1037,251626009575349),(1159,250355882964620),(1403,248746874460559)]
theorem checked20 : t20.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,247709448042253),(1891,247586311736452),(2257,247617813949138),(2501,247864377403982)]
theorem checked21 : t21.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,248033367956162),(2867,248438763048134),(3233,249165812257298),(3599,249981733997377)]
theorem checked22 : t22.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r89 := by decide +kernel
theorem costs : ∀ p∈tbl,r89.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r89.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r89.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(146896146722429:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(278851683282629414433561589:ℚ)/43742761276500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(7503352728497:ℚ)/21484375000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(38501358820679937:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1250371155653715317:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(11166595025896086787:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(61513804471072913789:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(122833848763117270241:ℚ)/73270312500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2400306393446587419083:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(70698612308233788321407:ℚ)/32517663750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(8261657535207175568600071:ℚ)/3414354693750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(1782736317988660285346083:ℚ)/669738805312500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(9294664081316732561071:ℚ)/3195701437500000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(2124734169192049153110557:ℚ)/671489756437500000000 := by decide +kernel
theorem energy_read : energyWith r89 (readCost tbl)=(172923522287147751580837364815837:ℚ)/2732829010749337500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r89.price≤(r89.fee:ℚ)/shortScale := by
  rw [priceWith_eq r89 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R89

theorem checked89 : r89.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R89.price
  · decide +kernel

namespace R90
def t0 : List (ℕ×ℕ) := [(1,1171879587739728),(13,599078670090046),(17,556228637918968),(19,539423464037687)]
theorem checked0 : t0.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,511855645851558),(29,480581879400565),(31,472019179817588),(37,450229033877773)]
theorem checked1 : t1.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,438195735769389),(43,432762727874582),(47,422868517736616),(53,410019918597157)]
theorem checked2 : t2.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,399044615525266),(61,395726830250754),(221,299202078904908),(247,293516404275464)]
theorem checked3 : t3.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(323,281349904270086),(299,284632610930042),(391,273959767664722),(437,270123255204685)]
theorem checked4 : t4.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(377,275291082042405),(493,266337454371338),(551,263178970334899),(667,258472220303761)]
theorem checked5 : t5.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(403,272883798897974),(527,264405847272492),(589,261434506898289),(713,257035720647986)]
theorem checked6 : t6.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(899,252834519623181),(481,267080159300709),(629,259822883915163),(703,257331248997513)]
theorem checked7 : t7.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(851,253720650156728),(1073,250415824447498),(1147,249672350195064),(533,264089218415717)]
theorem checked8 : t8.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(697,257512861990099),(779,255288344786398),(943,252116032278357),(1189,249308513848084)]
theorem checked9 : t9.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1271,248701266602594),(1517,247501847706753),(559,262792545240030),(731,256525381577228)]
theorem checked10 : t10.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(817,254422025111641),(989,251448378335654),(1247,248865980137839),(1333,248320356910946)]
theorem checked11 : t11.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1591,247277725118043),(1763,246931710693120),(611,260522069429559),(799,254820899980466)]
theorem checked12 : t12.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(893,252939145601039),(1081,250328548661796),(1363,248157200197146),(1457,247724006756651)]
theorem checked13 : t13.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1739,246967256794565),(1927,246779013703197),(2021,246751795650967),(689,257760180407935)]
theorem checked14 : t14.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(901,252800014235246),(1007,251208030707903),(1219,249071436429819),(1537,247436130307971)]
theorem checked15 : t15.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1643,247149371950838),(1961,246764655637422),(2173,246781446257899),(2279,246846659602694)]
theorem checked16 : t16.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2491,247063021038248),(767,255581786556844),(1003,251260481726998),(1121,249917815760983)]
theorem checked17 : t17.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1357,248188796887447),(1711,247013562600805),(1829,246852335784132),(2183,246786168422505)]
theorem checked18 : t18.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2419,246978251308625),(2537,247122504933202),(2773,247482609098505),(3127,248150330472110)]
theorem checked19 : t19.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(793,254958379529541),(1037,250831344775992),(1159,249564406615420),(1403,247959121395132)]
theorem checked20 : t20.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1769,246923401181128),(1891,246800215099738),(2257,246830477301695),(2501,247075613564750)]
theorem checked21 : t21.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2623,247243772328632),(2867,247647334589940),(3233,248371348753574),(3599,249184039942333)]
theorem checked22 : t22.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22
theorem keys : tbl.map Prod.fst=neededCosts r90 := by decide +kernel
theorem costs : ∀ p∈tbl,r90.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r90.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r90.U=[13,17,19,23,29,31,37,41,43,47,53,59,61] := by decide +kernel
theorem price0 : readCost tbl 1=(73242474233733:ℚ)/62500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(106926800178236493951257207:ℚ)/16824138952500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(74800519726227:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(4797681371302437:ℚ)/7304687500000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1246464741128345597:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(252990579393324229:ℚ)/215156250000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(530914439295393361:ℚ)/369750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(4163200898599006921961:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4785470478807398200097:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(1566119121365112841643:ℚ)/722614750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(24706597350000091429313261:ℚ)/10243064081250000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(29618164561995928536671:ℚ)/11162313421875000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(353761526442878051185673:ℚ)/122017691250000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(11497658528892190288578709:ℚ)/3645230106375000000000 := by decide +kernel
theorem energy_read : energyWith r90 (readCost tbl)=(19153996486101118578751420777723:ℚ)/303647667861037500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61] <;> norm_num
theorem price : r90.price≤(r90.fee:ℚ)/shortScale := by
  rw [priceWith_eq r90 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R90

theorem checked90 : r90.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R90.price
  · decide +kernel

namespace R91
def t0 : List (ℕ×ℕ) := [(1,1240881793510154),(13,632721651085057),(17,587063486887710),(19,569141892369143)]
theorem checked0 : t0.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,539720658958034),(29,506305260318178),(31,497147743692853),(37,473824890717100)]
theorem checked1 : t1.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,460932077109569),(43,455107599266428),(47,444494586613277),(53,430700185022728)]
theorem checked2 : t2.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,418904638929732),(61,415336446900314),(67,405541979398173),(221,310684736362931)]
theorem checked3 : t3.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,304428508880813),(323,290965350568126),(299,294609904321330),(391,282718312303431)]
theorem checked4 : t4.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,278407688998441),(377,284208981516281),(493,274128010889947),(551,270532105610218)]
theorem checked5 : t5.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,265113596948183),(403,281511708965420),(527,271932056928607),(589,268533565364918)]
theorem checked6 : t6.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,263440154426829),(899,258460198613278),(481,274969969756156),(629,266677544784397)]
theorem checked7 : t7.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,263785375753456),(851,259524494731148),(1073,255492334769460),(1147,254551666593147)]
theorem checked8 : t8.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,271571171005352),(697,263997272708095),(779,261387234746342),(943,257589617430276)]
theorem checked9 : t9.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,254083675929299),(1271,253287270066153),(1517,251610590838329),(559,270090247510108)]
theorem checked10 : t10.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,262842736647063),(817,260360716529071),(989,256773165439782),(1247,253505527657708)]
theorem checked11 : t11.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,252774407960731),(1591,251263948742843),(1763,250662222352709),(611,267484006823682)]
theorem checked12 : t12.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,260834163536947),(893,258586366012151),(1081,255382833564008),(1363,252550477360076)]
theorem checked13 : t13.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,251938514991899),(1739,250731258903247),(1927,250297004180649),(2021,250159371492726)]
theorem checked14 : t14.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,264285530652583),(901,258418557042737),(1007,256477192622804),(1219,253775318351896)]
theorem checked15 : t15.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,251510932585725),(1643,251054262134506),(1961,250241827668563),(2173,250025355884856)]
theorem checked16 : t16.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,249985951372774),(2491,250012925740117),(767,261733521641742),(1003,256541884336049)]
theorem checked17 : t17.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,254864332520155),(1357,252594076485148),(1711,250817484716774),(1829,250494029001682)]
theorem checked18 : t18.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,250019894169719),(2419,249989751666371),(2537,250034403353707),(2773,250214308748931)]
theorem checked19 : t19.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,250650351915978),(793,260997017818932),(1037,256010815121239),(1159,254413424294408)]
theorem checked20 : t20.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,252274251891816),(1769,250645642306159),(1891,250362572894848),(2257,249990893144031)]
theorem checked21 : t21.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,250017169079493),(2623,250087254382970),(2867,250313416509496),(3233,250809416633633)]
theorem checked22 : t22.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,251429482604719),(871,259065423921387),(1139,254645924702376),(1273,253269601385965)]
theorem checked23 : t23.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,251491548779519),(1943,250270244941061),(2077,250098255103149),(2479,250008154419668)]
theorem checked24 : t24.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,250189400275762),(2881,250329321126540),(3149,250682453955667),(3551,251342954766655)]
theorem checked25 : t25.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,252103241892833),(4087,252371226628840)]
theorem checked26 : t26.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r91 := by decide +kernel
theorem costs : ∀ p∈tbl,r91.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r91.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r91.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(620440896755077:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5438163837320534452175835601:ℚ)/765498322338750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(310684736362931:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(79505274973902387:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(429045055660084187:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(11453421304509172759:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(125954669729753179351:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1421168088601698006553:ℚ)/830396875000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(376232470377961962379:ℚ)/192177562500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(224806502056163194657:ℚ)/101617699218750000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(171678779465287356562949:ℚ)/69839073281250000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(109565572095871915407131:ℚ)/40590230625000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(3952354846782574898607317:ℚ)/1342194603750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(3267079417332117340534663:ℚ)/1020664429785000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(5205428471186258963378425027:ℚ)/1507799725818750000000000 := by decide +kernel
theorem energy_read : energyWith r91 (readCost tbl)=(1560388271161494278292470300013047:ℚ)/21316066283844832500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r91.price≤(r91.fee:ℚ)/shortScale := by
  rw [priceWith_eq r91 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R91

theorem checked91 : r91.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R91.price
  · decide +kernel

namespace R92
def t0 : List (ℕ×ℕ) := [(1,1236788327728658),(13,630604883662320),(17,585097259636234),(19,567234826416849)]
theorem checked0 : t0.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,537910802119176),(29,504605937074459),(31,495478735517243),(37,472233134894992)]
theorem checked1 : t1.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,459383053032325),(43,453577885899511),(47,443000069749062),(53,429251433623163)]
theorem checked2 : t2.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,417495037434056),(61,413938691212054),(67,404176746310443),(221,309634852774232)]
theorem checked3 : t3.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,303399429847920),(323,289981023786850),(299,293613466320727),(391,281761376181160)]
theorem checked4 : t4.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,277465057777997),(377,283247096399308),(493,273199570104497),(551,269615575700858)]
theorem checked5 : t5.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,264214983732370),(403,280558777983918),(527,271010891478935),(589,267623648936814)]
theorem checked6 : t6.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,262547063799844),(899,257583493252048),(481,274038738342948),(629,265773765107139)]
theorem checked7 : t7.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,262891146376834),(851,258644295627705),(1073,254625334695412),(1147,253687725786601)]
theorem checked8 : t8.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,270651200733976),(697,263102344224555),(779,260500909255836),(943,256715765433071)]
theorem checked9 : t9.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,253221252655649),(1271,252427420355918),(1517,250756099349129),(559,269175180218149)]
theorem checked10 : t10.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,261951615955581),(817,259477768807510),(989,255901985004768),(1247,252644973934006)]
theorem checked11 : t11.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,251916207910742),(1591,250410546733995),(1763,249810678199180),(611,266577561324742)]
theorem checked12 : t12.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,259949658400141),(893,257709246778586),(1081,254516190149988),(1363,251692995204604)]
theorem checked13 : t13.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,251082985041399),(1739,249879504824578),(1927,249446542985676),(2021,249309294681621)]
theorem checked14 : t14.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,263389650958419),(901,257541988261531),(1007,255606979447255),(1219,252913892996808)]
theorem checked15 : t15.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,250656755307913),(1643,250201513578401),(1961,249391523272120),(2173,249175609310753)]
theorem checked16 : t16.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,249136257528177),(2491,249162990670083),(767,260846055879298),(1003,255671459803160)]
theorem checked17 : t17.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,253999376074445),(1357,251736454685230),(1711,249965466957709),(1829,249642990653808)]
theorem checked18 : t18.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,249170158295472),(2419,249139944382431),(2537,249184364840742),(2773,249363512215711)]
theorem checked19 : t19.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,249797878842594),(793,260111976780607),(1037,255142124622796),(1159,253549932108230)]
theorem checked20 : t20.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,251417652860755),(1769,249794148391806),(1891,249511922129062),(2257,249141198974908)]
theorem checked21 : t21.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,249167212912228),(2623,249236981038675),(2867,249462228780011),(3233,249956349589817)]
theorem checked22 : t22.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,250574138127786),(871,258186732471814),(1139,253781677855188),(1273,252409808620496)]
theorem checked23 : t23.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,250637432531018),(1943,249419860148826),(2077,249248338565715),(2479,249158243618572)]
theorem checked24 : t24.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,249338703814946),(2881,249478071423812),(3149,249829860534371),(3551,250487925528484)]
theorem checked25 : t25.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,251245460607302),(4087,251512482707055)]
theorem checked26 : t26.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r92 := by decide +kernel
theorem costs : ∀ p∈tbl,r92.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r92.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r92.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(618394163864329:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(774272329204745469134460161:ℚ)/109356903191250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(38704356596779:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(396182090846667:ℚ)/584375000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(15091520388682979:ℚ)/15750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1426828414708590703:ℚ)/1183359375000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(12552787003357787377:ℚ)/8541225000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1062262034159434035047:ℚ)/622797656250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4874431065406602921217:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(8961748585148224989397:ℚ)/4064707968750000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(18820566376598062425405011:ℚ)/7682298060937500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(900846629046911477307493:ℚ)/334869402656250000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(5182801882984774926499:ℚ)/1766045531250000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(59633327262965207038483:ℚ)/18693487725000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(27019468722316883029312169:ℚ)/7853123571972656250000 := by decide +kernel
theorem energy_read : energyWith r92 (readCost tbl)=(1555111983013608626341345900015387:ℚ)/21316066283844832500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r92.price≤(r92.fee:ℚ)/shortScale := by
  rw [priceWith_eq r92 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R92

theorem checked92 : r92.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R92.price
  · decide +kernel

namespace R93
def t0 : List (ℕ×ℕ) := [(1,1232627751675496),(13,628467045993970),(17,583112466512737),(19,565310145640072)]
theorem checked0 : t0.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,536084853386132),(29,502892194795362),(31,493795756399879),(37,470628529621269)]
theorem checked1 : t1.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,457821787505491),(43,452036203015881),(47,441494074552114),(53,427791834140055)]
theorem checked2 : t2.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,416075119647991),(61,412530778841725),(67,402801791721276),(221,308579295143721)]
theorem checked3 : t3.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,302364941069712),(323,288991864187331),(299,292612037778516),(391,280799970860538)]
theorem checked4 : t4.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,276518152697914),(377,282280675502119),(493,272267054640619),(551,268695143960432)]
theorem checked5 : t5.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,263312743071242),(403,279601432036622),(527,270085756201629),(589,266709929581445)]
theorem checked6 : t6.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,261650435266013),(899,256703538385102),(481,273103392568674),(629,264866276629850)]
theorem checked7 : t7.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,261993360386972),(851,257760781796497),(1073,253755283587066),(1147,252820804350599)]
theorem checked8 : t8.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,269727278071105),(697,262203847709057),(779,259611160056898),(943,255838719273986)]
theorem checked9 : t9.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,252355885774888),(1271,251564694009088),(1517,249898898907780),(559,268256232765789)]
theorem checked10 : t10.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,261056990046141),(817,258591456703427),(989,255027664266679),(1247,251781524650125)]
theorem checked11 : t11.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,251055177754052),(1591,249554478590095),(1763,248956557087845),(611,265667365829617)]
theorem checked12 : t12.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,259061761310673),(893,256828870176261),(1081,253646503658095),(1363,250832704325740)]
theorem checked13 : t13.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,250224709112779),(1739,249025162118830),(1927,248593578855572),(2021,248456753400868)]
theorem checked14 : t14.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,262490187773282),(901,256662172578095),(1007,254733646032541),(1219,252049549310071)]
theorem checked15 : t15.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,249799880946709),(1643,249346127274388),(1961,248538730158459),(2173,248323455340671)]
theorem checked16 : t16.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,248284192832713),(2491,248310751103596),(767,259955146756718),(1003,254797910619118)]
theorem checked17 : t17.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,253131415053409),(1357,250876019941102),(1711,249110846658896),(1829,248789406287372)]
theorem checked18 : t18.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,248318018580074),(2419,248287810987500),(2537,248332035187170),(2773,248510488104055)]
theorem checked19 : t19.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,248943260667309),(793,259223534390111),(1037,254270346158487),(1159,252683470073771)]
theorem checked20 : t20.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,250558272561748),(1769,248940080401083),(1891,248658752975617),(2257,248289126570710)]
theorem checked21 : t21.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,248314955181205),(2623,248384440637087),(2867,248608836733591),(3233,249101159683762)]
theorem checked22 : t22.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,249716740564818),(871,257304754127906),(1139,252914443097359),(1273,251547140771506)]
theorem checked23 : t23.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,249780621545794),(1943,248566979156732),(2077,248395979277975),(2479,248306024779925)]
theorem checked24 : t24.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,248485773148089),(2881,248624620778465),(3149,248975126710795),(3551,249630834611294)]
theorem checked25 : t25.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,250385685201526),(4087,250651765181468)]
theorem checked26 : t26.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r93 := by decide +kernel
theorem costs : ∀ p∈tbl,r93.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r93.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r93.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(154078468959437:ℚ)/125000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(189526184634602635624085731:ℚ)/26859590257500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(308579295143721:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(19741548279284703:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(71022368386938701:ℚ)/74375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(2843916053695167817:ℚ)/2366718750000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1954676400142478143:ℚ)/1334566406250000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(1260278516073559197:ℚ)/741425781250000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2428889382815633723407:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(3969390331567197829807:ℚ)/1806536875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(10717856158208698175400587:ℚ)/4389884606250000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(513009921054464998547179:ℚ)/191353944375000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(140195097958670451460043:ℚ)/47935521562500000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(6760097359697639849847133:ℚ)/2126384228718750000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(5169996992177995847555723329:ℚ)/1507799725818750000000000 := by decide +kernel
theorem energy_read : energyWith r93 (readCost tbl)=(44280248089470932065037480372621:ℚ)/609030465252709500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r93.price≤(r93.fee:ℚ)/shortScale := by
  rw [priceWith_eq r93 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R93

theorem checked93 : r93.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R93.price
  · decide +kernel

namespace R94
def t0 : List (ℕ×ℕ) := [(1,1229064035186802),(13,626566116768209),(17,581342441323514),(19,563591706176269)]
theorem checked0 : t0.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,534451344883054),(29,501355509435827),(31,492285671491772),(37,469186317961895)]
theorem checked1 : t1.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,456417172194357),(43,450648589746822),(47,440137468884430),(53,426475583097686)]
theorem checked2 : t2.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,414793421154435),(61,411259540645183),(67,401559285097480),(221,307616112893653)]
theorem checked3 : t3.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,301420198326693),(323,288086750495183),(299,291696206124325),(391,279919067396614)]
theorem checked4 : t4.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,275649869983402),(377,281395401448024),(493,271411268658926),(551,267849823107968)]
theorem checked5 : t5.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,262483102905382),(403,278724064133760),(527,269236365568929),(589,265870406978722)]
theorem checked6 : t6.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,260825607328795),(899,255892891218438),(481,272245151218474),(629,264032124289270)]
theorem checked7 : t7.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,261167541213441),(851,256947126820420),(1073,252952918175262),(1147,252021016073285)]
theorem checked8 : t8.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,268878937153421),(697,261377419711261),(779,258792207838856),(943,255030519760787)]
theorem checked9 : t9.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,251557366931980),(1271,250768310155740),(1517,249106839810424),(559,267412195099640)]
theorem checked10 : t10.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,260233875460181),(817,257775428346031),(989,254221747759628),(1247,250984559328229)]
theorem checked11 : t11.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,250260147091397),(1591,248763261684760),(1763,248166707493437),(611,264830881940042)]
theorem checked12 : t12.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,258244385746459),(893,256017867283993),(1081,252844439769439),(1363,250038257707676)]
theorem checked13 : t13.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,249431831133942),(1739,248235164812897),(1927,247804432386391),(2021,247667804561110)]
theorem checked14 : t14.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,261662931074524),(901,255851642765917),(1007,253928553703037),(1219,251251861276945)]
theorem checked15 : t15.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,249008066785932),(1643,248555403974295),(1961,247749670581456),(2173,247534573938996)]
theorem checked16 : t16.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,247495205340419),(2491,247521254088543),(767,259135205897627),(1003,253992638315710)]
theorem checked17 : t17.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,252330773637228),(1357,250081459976343),(1711,248320660644606),(1829,247999900573388)]
theorem checked18 : t18.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,247529132097660),(2419,247498526223828),(2537,247542383995438),(2773,247719853270327)]
theorem checked19 : t19.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,248150697805854),(793,258405694884583),(1037,253466548331737),(1159,251884057769457)]
theorem checked20 : t20.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,249764539510038),(1769,248150265778848),(1891,247869494053300),(2257,247500170229401)]
theorem checked21 : t21.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,247525425832435),(2623,247594466007658),(2867,247817734911350),(3233,248307943490025)]
theorem checked22 : t22.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,248921085342677),(871,256492398439567),(1139,252114398024851),(1273,250750803855253)]
theorem checked23 : t23.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,248988854782722),(1943,247777875847892),(2077,247607088643008),(2479,247516565673155)]
theorem checked24 : t24.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,247695260659462),(2881,247833446299831),(3149,248182430649431),(3551,248835512457456)]
theorem checked25 : t25.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,249587487119651),(4087,249852574400393)]
theorem checked26 : t26.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r94 := by decide +kernel
theorem costs : ∀ p∈tbl,r94.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r94.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r94.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(614532017593401:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5384975849256977766028041647:ℚ)/765498322338750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(307616112893653:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(78719177839467711:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(318598544280225941:ℚ)/334687500000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(5669950589746895671:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(41568498471207755539:ℚ)/28470750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(70353000924528361579:ℚ)/41519843750000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(4842436781283205432109:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(523699860974140323521:ℚ)/239100468750000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(424929508840727888282081:ℚ)/174597683203125000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(1193230817699353224196469:ℚ)/446492536875000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(217389597014696866663283:ℚ)/74566366875000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(13477289358288210636969679:ℚ)/4252768457437500000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(1288393843928739603651413197:ℚ)/376949931454687500000000 := by decide +kernel
theorem energy_read : energyWith r94 (readCost tbl)=(702255326153685195681307234818509:ℚ)/9689121038111287500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r94.price≤(r94.fee:ℚ)/shortScale := by
  rw [priceWith_eq r94 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R94

theorem checked94 : r94.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R94.price
  · decide +kernel

namespace R95
def t0 : List (ℕ×ℕ) := [(1,1304946326032763),(13,663709766924762),(17,615446922654425),(19,596490349341401)]
theorem checked0 : t0.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,565351471056538),(29,529951990264746),(31,520243501185145),(37,495501009484955)]
theorem checked1 : t1.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,481812103883031),(43,475625036916615),(47,464346230272823),(53,449675705735834)]
theorem checked2 : t2.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,437120249029060),(61,433320045333575),(67,422883183533741),(221,321122115824213)]
theorem checked3 : t3.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,314333759592016),(323,299659152407708),(299,303642098808281),(391,290609613039457)]
theorem checked4 : t4.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,285854211969821),(377,292249650104876),(493,281110563401849),(551,277103120296732)]
theorem checked5 : t5.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,271013614926370),(403,289280515248564),(527,278665975974905),(589,274865255899580)]
theorem checked6 : t6.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,269116388723114),(899,263399279857430),(481,282045822025218),(629,272778820116636)]
theorem checked7 : t7.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,269508561343906),(851,264632462429287),(1073,259909847746749),(1147,258781493763013)]
theorem checked8 : t8.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,278263442641286),(697,269749066643697),(779,266774562182966),(943,262384404813083)]
theorem checked9 : t9.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,258214277413905),(1271,257237490197465),(1517,255104610492376),(559,276609066092583)]
theorem checked10 : t10.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,268436672784997),(817,265596410218847),(989,261426672794033),(1247,257506830653436)]
theorem checked11 : t11.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,256598659477384),(1591,254640580524335),(1763,253793451538209),(611,273686447049793)]
theorem checked12 : t12.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,266140456431417),(893,263545874788754),(1081,259779204009226),(1363,256316670889499)]
theorem checked13 : t13.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,255533775614791),(1739,253894660544086),(1927,253223835242677),(2021,252979836095787)]
theorem checked14 : t14.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,270075993225992),(901,263350870615645),(1007,261077855594549),(1219,257837974009714)]
theorem checked15 : t15.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,254972444907153),(1643,254352899843049),(1961,253129351018478),(2173,252687923552335)]
theorem checked16 : t16.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,252547436262565),(2491,252391099046755),(767,267170844571633),(1003,261154177477322)]
theorem checked17 : t17.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,259158145378705),(1357,256371738121961),(1711,254019222356025),(1829,253539885971675)]
theorem checked18 : t18.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,252672627439949),(2419,252427592060104),(2537,252375736767010),(2773,252380717563407)]
theorem checked19 : t19.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,252591195300529),(793,266327327998791),(1037,260526235454860),(1159,258614393310754)]
theorem checked20 : t20.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,255965752707660),(1769,253768924891893),(1891,253332110711202),(2257,252572798260126)]
theorem checked21 : t21.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,252387250989968),(2623,252362224510540),(2867,252416018273635),(3233,252689803363018)]
theorem checked22 : t22.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,253121494399008),(871,264101474161602),(1139,258895224112605),(1273,257215625236745)]
theorem checked23 : t23.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,254946630815429),(1943,253178456678489),(2077,252858636235690),(2479,252396099193258)]
theorem checked24 : t24.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,252374011838771),(2881,252422678166047),(3149,252610507008009),(3551,253058045857377)]
theorem checked25 : t25.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,253637935651614),(4087,253851659160832)]
theorem checked26 : t26.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r95 := by decide +kernel
theorem costs : ∀ p∈tbl,r95.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r95.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r95.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(1304946326032763:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(74360287433606822365604729:ℚ)/10006514017500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(29192919620383:ℚ)/78125000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(2562189551960613:ℚ)/3652343750000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(1323817897058881787:ℚ)/1338750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(5870822768784814639:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(12890851331966849561:ℚ)/8541225000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(181339556448003887163:ℚ)/103799609375000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(415299422030599392751:ℚ)/208192359375000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(4067414517950219244059:ℚ)/1806536875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(1476257747485454328609439:ℚ)/590946004687500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(203788605068799334460339:ℚ)/74415422812500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(166823806785246221857163:ℚ)/55924775156250000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(540359881957816410021977:ℚ)/166775233625000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(105251417909242185359454731:ℚ)/30155994516375000000000 := by decide +kernel
theorem energy_read : energyWith r95 (readCost tbl)=(16010952073781782741651091550224489:ℚ)/213160662838448325000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r95.price≤(r95.fee:ℚ)/shortScale := by
  rw [priceWith_eq r95 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R95

theorem checked95 : r95.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R95.price
  · decide +kernel

def rows : List ShortBesselRow := [r88,r89,r90,r91,r92,r93,r94,r95]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked88,checked89,checked90,checked91,checked92,checked93,checked94,checked95,decide_true,Bool.true_and]
end G11
end Second.Early.ShortBesselRows
