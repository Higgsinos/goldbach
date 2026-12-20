import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G13
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R104
def t0 : List (ℕ×ℕ) := [(1,1429623545947808),(13,723692094356597),(17,670297466898106),(19,649297836850421)]
theorem checked0 : t0.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,614762443221348),(29,575428939735071),(31,564625668426318),(37,537057094033752)]
theorem checked1 : t1.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,521779782478579),(43,514868322757624),(47,502257755241350),(53,485831368639653)]
theorem checked2 : t2.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,471749592827003),(61,467482720190561),(67,455752038679917),(71,448704476207859)]
theorem checked3 : t3.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,445382698290447),(221,339870384621976),(247,331970730211482),(323,314748356093482)]
theorem checked4 : t4.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,319445630391885),(391,303995641053464),(437,298290253520708),(377,305953711753569)]
theorem checked5 : t5.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,292550606920981),(551,287655100832945),(667,280107418814435),(403,302405361048752)]
theorem checked6 : t6.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,289570031102119),(589,284898662500160),(713,277720815121447),(899,270379552839146)]
theorem checked7 : t7.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,293686581454952),(629,282311391939287),(703,278215796608352),(851,271986579375797)]
theorem checked8 : t8.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,265728375984575),(1147,264179098574296),(533,289077556604486),(697,278518910062011)]
theorem checked9 : t9.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,274744745445500),(943,269044394797424),(1189,263388688833576),(1271,262004939208002)]
theorem checked10 : t10.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,258835242874641),(559,287048084295475),(731,276860715919677),(817,273232549273274)]
theorem checked11 : t11.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,267772257122389),(1247,262389692371864),(1333,261080935540476),(1591,258102523432982)]
theorem checked12 : t12.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,256690942606628),(611,283439106265948),(799,273932225254363),(893,270571423842589)]
theorem checked13 : t13.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,265550395454256),(1363,260667233700992),(1457,259495490420090),(1739,256866371734918)]
theorem checked14 : t14.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,255648153304814),(2021,255156751886197),(689,278930419166442),(901,270316139995668)]
theorem checked15 : t15.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,267305627142458),(1219,262859279326316),(1537,258628753177763),(1643,257635860432951)]
theorem checked16 : t16.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,255462337676597),(2173,254496015700379),(2279,254118383522409),(2491,253529807251810)]
theorem checked17 : t17.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,275250988251391),(1003,267407887742853),(1121,264699431700110),(1357,260748332264068)]
theorem checked18 : t18.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,257079284118185),(1829,256240093075734),(2183,254457683773928),(2419,253707310700708)]
theorem checked19 : t19.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,253427223288104),(2773,253016336012380),(3127,252686068049434),(793,274172000130496)]
theorem checked20 : t20.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,266563715230666),(1159,263947134014533),(1403,260146597825656),(1769,256648073043871)]
theorem checked21 : t21.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,255855532602068),(2257,254191719297787),(2501,253506812573390),(2623,253256277507080)]
theorem checked22 : t22.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,252899204141700),(3233,252638821069967),(3599,252613340230161),(871,271296528643441)]
theorem checked23 : t23.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,264336574430642),(1273,261973587645565),(1541,258588229632370),(1943,255559526652720)]
theorem checked24 : t24.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,254895431115225),(2479,253557921758604),(2747,253053042004420),(2881,252883744811343)]
theorem checked25 : t25.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,252674556185309),(3551,252606132422856),(3953,252744609474096),(4087,252824716206800)]
theorem checked26 : t26.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,269636044748713),(1207,263067683458060),(1349,260857726839337),(1633,257722717164589)]
theorem checked27 : t27.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,254977032488124),(2201,254390156773197),(2627,253248952504123),(2911,252852264796017)]
theorem checked28 : t28.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,252731769065323),(3337,252611385066185),(3763,252658172335858),(4189,252894974887507)]
theorem checked29 : t29.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,253004744805758),(4757,253402901076657),(949,268871623738810),(1241,262488399801247)]
theorem checked30 : t30.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,260350756451390),(1679,257333997129381),(2117,254721878354081),(2263,254171467088322)]
theorem checked31 : t31.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,253122850168386),(2993,252777168610895),(3139,252679674459300),(3431,252601138279484)]
theorem checked32 : t32.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,252702202768778),(4307,252985276893359),(4453,253109030720908),(4891,253545528973728)]
theorem checked33 : t33.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,253878772040745)]
theorem checked34 : t34.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r104 := by decide +kernel
theorem costs : ∀ p∈tbl,r104.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r104.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r104.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(44675735810869:ℚ)/31250000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(3735864481947508031406896455343:ℚ)/416686253459726250000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(42483798077747:ℚ)/107421875000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(43181415791444847:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(693245159996908787:ℚ)/669375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(69383146501262297:ℚ)/53789062500000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(133576049091371875127:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(4483877039261883563359:ℚ)/2491190625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2938800430953461927:ℚ)/1435809375000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(14984726872386877585453:ℚ)/6503532750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(244684033763279695161431:ℚ)/96028725761718750000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(1863569326723618089863983:ℚ)/669738805312500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(40541351268055473614879:ℚ)/13421946037500000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(20891113958346624983250199:ℚ)/6379152686156250000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(884009517091960139812075181:ℚ)/251299954303125000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(82430055290344345341378851:ℚ)/21871380638250000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(139788348683012732525030625551:ℚ)/34723854454977187500000000 := by decide +kernel
theorem energy_read : energyWith r104 (readCost tbl)=(8402275090642915973151085617610052207:ℚ)/87022840603796528681250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r104.price≤(r104.fee:ℚ)/shortScale := by
  rw [priceWith_eq r104 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R104

theorem checked104 : r104.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R104.price
  · decide +kernel

namespace R105
def t0 : List (ℕ×ℕ) := [(1,1424681117368025),(13,721230212650872),(17,668020201763599),(19,647093076311872)]
theorem checked0 : t0.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,612676796328519),(29,573478767703603),(31,562712671131969),(37,535238895222949)]
theorem checked1 : t1.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,520014076032420),(43,513126354402587),(47,500559084057272),(53,484189066978729)]
theorem checked2 : t2.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,470155589169883),(61,465903346544603),(67,454212875622243),(71,447189463273600)]
theorem checked3 : t3.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,443879066255157),(221,338727690006859),(247,330855028610147),(323,313691505806693)]
theorem checked4 : t4.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,318372727658545),(391,302975544994244),(437,297289666589752),(377,304926921620032)]
theorem checked5 : t5.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,291569654374287),(551,286690903965756),(667,279169078968461),(403,301390702173805)]
theorem checked6 : t6.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,288599278904241),(589,283943904774900),(713,276790659719186),(899,269474612026228)]
theorem checked7 : t7.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,292701742134849),(629,281365497958439),(703,277283943343381),(851,271076112730143)]
theorem checked8 : t8.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,264839457544121),(1147,263295529955112),(533,288108490127720),(697,277586017181245)]
theorem checked9 : t9.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,273824803610838),(943,268144048452549),(1189,262507852887860),(1271,261128893737516)]
theorem checked10 : t10.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,257970213457954),(559,286085965763442),(731,275933511343190),(817,272317801046461)]
theorem checked11 : t11.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,266876291763950),(1247,261512313999323),(1333,260208094343470),(1591,257240052654226)]
theorem checked12 : t12.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,255833421027588),(611,282489348333378),(799,273015073641663),(893,269665823045026)]
theorem checked13 : t13.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,264662091205321),(1363,259795828792554),(1457,258628160087741),(1739,256008233324456)]
theorem checked14 : t14.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,254794312221934),(2021,254304655893217),(689,277996115025174),(901,269411417320196)]
theorem checked15 : t15.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,266411269687480),(1219,261980275132983),(1537,257764444227099),(1643,256775022569228)]
theorem checked16 : t16.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,254609155494563),(2173,253646282132076),(2279,253270011876581),(2491,252683586338652)]
theorem checked17 : t17.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,274329308363715),(1003,266513177875436),(1121,263814065416181),(1357,259876645711128)]
theorem checked18 : t18.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,256220397827084),(1829,255384159578160),(2183,253608087987017),(2419,252860436381893)]
theorem checked19 : t19.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,252581382574755),(2773,252172048184567),(3127,251843122071222),(793,273254025037486)]
theorem checked20 : t20.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,265671915357451),(1159,263064367112205),(1403,259277002089083),(1769,255790702288825)]
theorem checked21 : t21.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,255000957394232),(2257,253343082310722),(2501,252660676701514),(2623,252411075811090)]
theorem checked22 : t22.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,252055374339220),(3233,251796098204330),(3599,251770910088244),(871,270388434250031)]
theorem checked23 : t23.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,263452461656336),(1273,261097650819612),(1541,257724062125061),(1943,254705999701602)]
theorem checked24 : t24.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,254044266912180),(2479,252711597002498),(2747,252208612618890),(2881,252039976367819)]
theorem checked25 : t25.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,251831662423487),(3551,251763700558057),(3953,251901919718743),(4087,251981821873943)]
theorem checked26 : t26.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,268733662033103),(1207,262187958043257),(1349,259985660441645),(1633,256861575159263)]
theorem checked27 : t27.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,254125577000597),(2201,253540803941452),(2627,252403778372873),(2911,252008622145615)]
theorem checked28 : t28.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,251888623285704),(3337,251768815513855),(3763,251815677693697),(4189,252051892282836)]
theorem checked29 : t29.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,252161358079602),(4757,252558359131516),(949,267971872178743),(1241,261610679594031)]
theorem checked30 : t30.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,259480451051141),(1679,256474217125055),(2117,253871334729994),(2263,253322903331642)]
theorem checked31 : t31.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,252278153543443),(2993,251933831953718),(3139,251836757358933),(3431,251758656796380)]
theorem checked32 : t32.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,251859613923562),(4307,252141944787928),(4453,252265347578582),(4891,252700562019147)]
theorem checked33 : t33.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,253032798831777)]
theorem checked34 : t34.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r105 := by decide +kernel
theorem costs : ∀ p∈tbl,r105.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r105.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r105.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(56987244694721:ℚ)/40000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(22339271345102447711468172624491:ℚ)/2500117520758357500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(338727690006859:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(86072707628853321:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(40642260103374841:ℚ)/39375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(12170490675072731189:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(33282103187196365737:ℚ)/21353062500000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(319204453930559458757:ℚ)/177942187500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(5096398740409188976927:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(74672963281659228028429:ℚ)/32517663750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(26012346009391512216791347:ℚ)/10243064081250000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(206371121872706412185569:ℚ)/74415422812500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(3086775864355363915667:ℚ)/1025358750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(41642659169780346608276933:ℚ)/12758305372312500000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(440528839371422632978467451:ℚ)/125649977151562500000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(1133737389068104793621332637:ℚ)/301825052807850000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(27864357145873978585847446943:ℚ)/6944770890995437500000000 := by decide +kernel
theorem energy_read : energyWith r105 (readCost tbl)=(1595060274258635512186975958911375039:ℚ)/16575779162627910225000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r105.price≤(r105.fee:ℚ)/shortScale := by
  rw [priceWith_eq r105 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R105

theorem checked105 : r105.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R105.price
  · decide +kernel

def rows : List ShortBesselRow := [r104,r105]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked104,checked105,decide_true,Bool.true_and]
end G13
end Second.Early.ShortBesselRows
