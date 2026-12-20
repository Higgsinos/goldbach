import Second.Early.ShortBesselRows
import Second.Early.ShortBesselSplit

namespace Second.Early.ShortBesselRows
namespace G12
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace R96
def t0 : List (ℕ×ℕ) := [(1,1299035138963797),(13,660780758761080),(17,612736688654916),(19,593865852616508)]
theorem checked0 : t0.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,562867578374314),(29,527627595528566),(31,517962786590139),(37,493331494937499)]
theorem checked1 : t1.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,479704037962801),(43,473544727471066),(47,462316493221954),(53,447711698232643)]
theorem checked2 : t2.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,435212450177258),(61,431429251417725),(67,421039073315841),(221,319732035864325)]
theorem checked3 : t3.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,312973934666146),(323,298364764136138),(299,302329943129083),(391,289355624748105)]
theorem checked4 : t4.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,284621478470076),(377,290988336131344),(493,279899057692917),(551,275909574864770)]
theorem checked5 : t5.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,269847430156079),(403,288032465362479),(527,277465422779462),(589,273681754003662)]
theorem checked6 : t6.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,267958752208295),(899,262267512057780),(481,280830128610626),(629,271604693431043)]
theorem checked7 : t7.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,268349156667009),(851,263495097007307),(1073,258794000914651),(1147,257670831794410)]
theorem checked8 : t8.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,277064693929121),(697,268588577930239),(779,265627498784638),(943,261257253511168)]
theorem checked9 : t9.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,257106231426410),(1271,256133968015959),(1517,254011092395943),(559,275417737007608)]
theorem checked10 : t10.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,267282102429918),(817,264454677086185),(989,260303887648067),(1247,256402058386056)]
theorem checked11 : t11.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,255498111966768),(1591,253549276146871),(1763,252706253195158),(611,272508240554841)]
theorem checked12 : t12.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,264996260864670),(893,262413440924601),(1081,258663956346317),(1363,255217441401336)]
theorem checked13 : t13.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,254438225250928),(1739,252806965678031),(1927,252139480421606),(2021,251896739011272)]
theorem checked14 : t14.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,268914031316555),(901,262219322807518),(1007,259956663287411),(1219,256731667716846)]
theorem checked15 : t15.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,253879555406790),(1643,253262978709273),(1961,252045479255397),(2173,251606396117400)]
theorem checked16 : t16.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,251466717564106),(2491,251311431197228),(767,266021990072299),(1003,260032636524797)]
theorem checked17 : t17.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,258045750058444),(1357,255272250983312),(1711,252930919038653),(1829,252453941607235)]
theorem checked18 : t18.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,251591185567991),(2419,251347642936398),(2537,251296212326772),(2773,251301545389779)]
theorem checked19 : t19.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,251511617467337),(793,265182287037803),(1037,259407565265629),(1159,257504501265588)]
theorem checked20 : t20.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,254868168387387),(1769,252681847189083),(1891,252247207261596),(2257,251491928940299)]
theorem checked21 : t21.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,251307616638221),(2623,251282898663639),(2867,251336833444049),(3233,251609939151461)]
theorem checked22 : t22.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,252040214434787),(871,262966517513151),(1139,257784038458598),(1273,256112204635866)]
theorem checked23 : t23.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,253853864257606),(1943,252094333311071),(2077,251776179243931),(2479,251316389400530)]
theorem checked24 : t24.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,251294829095643),(2881,251343484991642),(3149,251530875110941),(3551,251976983741225)]
theorem checked25 : t25.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,252554818025591),(4087,252767758211539)]
theorem checked26 : t26.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r96 := by decide +kernel
theorem costs : ∀ p∈tbl,r96.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r96.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r96.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(1299035138963797:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(149042771976408049857859351:ℚ)/20144692693125000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(12789281434573:ℚ)/34375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(40817815022949963:ℚ)/58437500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(43936790771290831:ℚ)/44625000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(11691048862001477729:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(42784493675411963957:ℚ)/28470750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(2166717066830449468693:ℚ)/1245595312500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(708882998312182177531:ℚ)/356901187500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(52370023008492901271:ℚ)/23360390625000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(796208202579595852037617:ℚ)/320095752539062500000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(608744405788725644689627:ℚ)/223246268437500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(1993308128505218578718767:ℚ)/671097301875000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(1055396850145109363414819:ℚ)/327136035187500000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(208974840659733598602769:ℚ)/60131594250000000000 := by decide +kernel
theorem energy_read : energyWith r96 (readCost tbl)=(55935861025251868394349890178677:ℚ)/747932150310345000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r96.price≤(r96.fee:ℚ)/shortScale := by
  rw [priceWith_eq r96 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R96

theorem checked96 : r96.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R96.price
  · decide +kernel

namespace R97
def t0 : List (ℕ×ℕ) := [(1,1295978682970638),(13,659059628102014),(17,611128274294293),(19,592302124263959)]
theorem checked0 : t0.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,561377751239140),(29,526222521536273),(31,516581091998145),(37,492009643054640)]
theorem checked1 : t1.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,478415452041427),(43,472271213271008),(47,461070511617387),(53,446501637878477)]
theorem checked2 : t2.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,434033228114288),(61,430259380339779),(67,419894923682645),(221,318841132294280)]
theorem checked3 : t3.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(247,312099995291629),(323,297527425066252),(299,301482684599812),(391,288540756425777)]
theorem checked4 : t4.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(437,283818364049923),(377,290169404152439),(493,279107613251830),(551,275127931205465)]
theorem checked5 : t5.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(667,269080530631906),(403,287220886774465),(527,276679964382453),(589,272905553201299)]
theorem checked6 : t6.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(713,267196395033460),(899,261518607718327),(481,280036388538883),(629,270833542926105)]
theorem checked7 : t7.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(703,267585863056207),(851,262743328999601),(1073,258053023708835),(1147,256932339239009)]
theorem checked8 : t8.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(533,276280219044818),(697,267824709363493),(779,264870701899626),(943,260510684804032)]
theorem checked9 : t9.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(1189,256368967288657),(1271,255398778676226),(1517,253280162548634),(559,274637297051668)]
theorem checked10 : t10.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(731,266521364915325),(817,263700653833029),(989,259559502444719),(1247,255666302713524)]
theorem checked11 : t11.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(1333,254764245076090),(1591,252819192972605),(1763,251977576644718),(611,271734896263937)]
theorem checked12 : t12.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(799,264240959014672),(893,261664197553426),(1081,257923269286820),(1363,254484147591010)]
theorem checked13 : t13.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1457,253706479834748),(1739,252078133891994),(1927,251411572157170),(2021,251169074521466)]
theorem checked14 : t14.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(689,268149380398903),(901,261470530337194),(1007,259213067680107),(1219,255995209515533)]
theorem checked15 : t15.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1537,253148870833054),(1643,252533397173827),(1961,251317673938447),(2173,250878883687204)]
theorem checked16 : t16.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(2279,250739163700131),(2491,250583506914643),(767,265264256416559),(1003,259288868429958)]
theorem checked17 : t17.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(1121,257306433725520),(1357,254538845829876),(1711,252201890526223),(1829,251725632467815)]
theorem checked18 : t18.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(2183,250863673982093),(2419,250619882460946),(2537,250568165341249),(2773,250572681005564)]
theorem checked19 : t19.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(3127,250781082607129),(793,264426545118799),(1037,258665211448737),(1159,256766372184683)]
theorem checked20 : t20.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1403,254135577065563),(1769,251953207581764),(1891,251519170407788),(2257,250764392489980)]
theorem checked21 : t21.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(2501,250579666831667),(2623,250554588003978),(2867,250607569847400),(3233,250878828746745)]
theorem checked22 : t22.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(3599,251306932688160),(871,262215985716675),(1139,257045297803413),(1273,255377061057783)]
theorem checked23 : t23.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1541,253123227229760),(1943,251366475667474),(2077,251048602853087),(2479,250588494879443)]
theorem checked24 : t24.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2747,250566068433965),(2881,250614158884336),(3149,250800223189230),(3551,251244000139731)]
theorem checked25 : t25.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3953,251819248126611),(4087,252031290455415)]
theorem checked26 : t26.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26
theorem keys : tbl.map Prod.fst=neededCosts r97 := by decide +kernel
theorem costs : ∀ p∈tbl,r97.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r97.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r97.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67] := by decide +kernel
theorem price0 : readCost tbl 1=(647989341485319:ℚ)/500000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5648513773930785731058678251:ℚ)/765498322338750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(7971028307357:ℚ)/21484375000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(81407119473115179:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(187770821380687201:ℚ)/191250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(777198489791716489:ℚ)/631125000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(127989417920558167549:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(864218448337816757783:ℚ)/498238125000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(2474004340647052028359:ℚ)/1249154156250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(2423016515555718212177:ℚ)/1083922125000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(38108402541942116886649027:ℚ)/15364596121875000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(3641966074355546027615353:ℚ)/1339477610625000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(283937785665135719088557:ℚ)/95871043125000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(5863104579333524485092937:ℚ)/1822615053187500000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(8359836837670353813871343:ℚ)/2412479561310000000000 := by decide +kernel
theorem energy_read : energyWith r97 (readCost tbl)=(7948567651425880095334139222560517:ℚ)/106580331419224162500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67] <;> norm_num
theorem price : r97.price≤(r97.fee:ℚ)/shortScale := by
  rw [priceWith_eq r97 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R97

theorem checked97 : r97.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R97.price
  · decide +kernel

namespace R98
def t0 : List (ℕ×ℕ) := [(1,1370958855260600),(13,695586618398605),(17,644597271819997),(19,624554437559958)]
theorem checked0 : t0.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,591608695771395),(29,554114880618274),(31,543823279434426),(37,517574961203106)]
theorem checked1 : t1.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,503039341966469),(43,496466045658509),(47,484477036198923),(53,468869870202329)]
theorem checked2 : t2.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,455499967793699),(61,451450702718481),(67,440323216310330),(71,433641748269602)]
theorem checked3 : t3.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,430493550361961),(221,331015068382944),(247,323632189792208),(323,307594471166507)]
theorem checked4 : t4.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,311959607413768),(391,297633676296595),(437,292370015658944),(377,299443870218816)]
theorem checked5 : t5.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,287093512620792),(551,282610985617629),(667,275741472499748),(403,296164839796585)]
theorem checked6 : t6.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,284362186082319),(589,280095715159163),(713,273582490820060),(899,266996760011714)]
theorem checked7 : t7.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,288136151132817),(629,277741373456891),(703,274029652246832),(851,268429865810610)]
theorem checked8 : t8.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,262886115505417),(1147,261532709570716),(533,283911537656534),(697,274303644691827)]
theorem checked9 : t9.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,270901442876420),(943,265810612342225),(1189,260846166231084),(1271,259651814322241)]
theorem checked10 : t10.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,256964721202827),(559,282056502404026),(731,272806295646371),(817,269544638476109)]
theorem checked11 : t11.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,264684757632299),(1247,259982853571111),(1333,258860537799242),(1591,256357087329004)]
theorem checked12 : t12.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,255208310854865),(611,278766727902929),(799,270171917270305),(893,267167567066468)]
theorem checked13 : t13.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,262730161832912),(1363,258508141613398),(1457,257517397558932),(1739,255349181262286)]
theorem checked14 : t14.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,254385860939797),(2021,254009679001188),(689,274675812143490),(901,266940327377599)]
theorem checked15 : t15.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,264272944053763),(1219,260388009526445),(1537,256792831448286),(1643,255973752607688)]
theorem checked16 : t16.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,254242578813540),(2173,253520728428445),(2279,253253562378750),(2491,252866356094901)]
theorem checked17 : t17.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,271356535367968),(1003,264363135695218),(1121,261986180630501),(1357,258577123806612)]
theorem checked18 : t18.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,255520956416319),(1829,254849325336949),(2183,253493126554219),(2419,252978162358714)]
theorem checked19 : t19.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,252804410840441),(2773,252587306849608),(3127,252509064017816),(793,270387082462360)]
theorem checked20 : t20.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,263619574072409),(1159,261330930048129),(1403,258066503156685),(1769,255173982323623)]
theorem checked21 : t21.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,254547088501546),(2257,253304550366906),(2501,252852282171220),(2623,252706820853459)]
theorem checked22 : t22.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,252541213057573),(3233,252529806171188),(3599,252717462195607),(871,267813813454030)]
theorem checked23 : t23.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,261669828306898),(1273,259624877950182),(1541,256759155640753),(1943,254317374985116)]
theorem checked24 : t24.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,253813619209327),(2479,252883701297997),(2747,252603782560058),(2881,252536062330795)]
theorem checked25 : t25.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,252511919929279),(3551,252684032070471),(3953,253028337298917),(4087,253170757314104)]
theorem checked26 : t26.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,266335691686383),(1207,260568195060283),(1349,258670251655430),(1633,256044861490675)]
theorem checked27 : t27.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,253874505372473),(2201,253444747126198),(2627,252702827989198),(2911,252526443903973)]
theorem checked28 : t28.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,252505404701097),(3337,252566175774938),(3763,252848386227815),(4189,253286593424823)]
theorem checked29 : t29.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,253457328746484),(4757,254022980328565),(949,265657450264365),(1241,260067917314179)]
theorem checked30 : t30.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,258239427779173),(1679,255727534422445),(2117,253685244335501),(2263,253290422165494)]
theorem checked31 : t31.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,252637152129785),(2993,252509566827526),(3139,252510524461760),(3431,252611300022286)]
theorem checked32 : t32.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,252945366676186),(4307,253427751804762),(4453,253611833325171),(4891,254214065785388)]
theorem checked33 : t33.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,254646815172799)]
theorem checked34 : t34.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r98 := by decide +kernel
theorem costs : ∀ p∈tbl,r98.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r98.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r98.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(6854794276303:ℚ)/5000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(5400901102808504612974441976759:ℚ)/625029380189589375000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(940383716997:ℚ)/2441406250 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(1915745813998341:ℚ)/2656250000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(79807508960959:ℚ)/78750000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(11987229354363614819:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(131341327236226931447:ℚ)/85412250000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(315742759217643578923:ℚ)/177942187500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(6475024964077966267:ℚ)/3202959375000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(37045126921776189008461:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(2280751630586409508827353:ℚ)/903799771875000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(176085532739459418003241:ℚ)/63784648125000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(2951356749920487133651:ℚ)/983292750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(83107265175963909844119781:ℚ)/25516610744625000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(586888245094259347992111841:ℚ)/167533302868750000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(257698776403367773013966893:ℚ)/68596602910875000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(19918138962994484049010642181:ℚ)/4960550636425312500000000 := by decide +kernel
theorem energy_read : energyWith r98 (readCost tbl)=(590052866443379815413336597614046107:ℚ)/6215917185985466334375000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r98.price≤(r98.fee:ℚ)/shortScale := by
  rw [priceWith_eq r98 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R98

theorem checked98 : r98.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R98.price
  · decide +kernel

namespace R99
def t0 : List (ℕ×ℕ) := [(1,1367185583823197),(13,693568982857597),(17,642719851859035),(19,622732395485588)]
theorem checked0 : t0.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,589877998782419),(29,552488611383478),(31,542225761168391),(37,516050938173155)]
theorem checked1 : t1.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,501556120625970),(43,495001299218665),(47,483046023463140),(53,467482843142632)]
theorem checked2 : t2.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,454150684311318),(61,450112861721895),(67,439016846214532),(71,432354293303695)]
theorem checked3 : t3.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,429215012624684),(221,330019602899914),(247,322657792355223),(323,306665816520568)]
theorem checked4 : t4.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,311018508115508),(391,296733389652209),(437,291484694606087),(377,298538432157748)]
theorem checked5 : t5.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,286223167243378),(551,281753333967970),(667,274903199865905),(403,295268731514592)]
theorem checked6 : t6.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,283499579018288),(589,279245171338095),(713,272750282921806),(899,266182932834288)]
theorem checked7 : t7.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,287262849101051),(629,276897470577585),(703,273196189499490),(851,267612058041925)]
theorem checked8 : t8.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,262083617365921),(1147,260733902090583),(533,283050206287441),(697,273469412713337)]
theorem checked9 : t9.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,270076742772375),(943,265000069207676),(1189,260049220742945),(1271,258858088131362)]
theorem checked10 : t10.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,256178105688792),(559,281200418686920),(731,271976264251127),(817,268723725908404)]
theorem checked11 : t11.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,263877321271344),(1247,259188237894425),(1333,258068927646083),(1591,255572041701444)]
theorem checked12 : t12.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,254426169311367),(611,277919934363951),(799,269349254756817),(893,266353266152314)]
theorem checked13 : t13.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,261928090186146),(1363,257717468702731),(1457,256729339244735),(1739,254566689299044)]
theorem checked14 : t14.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,253605719512057),(2021,253230416638051),(689,273840534909237),(901,266126656673351)]
theorem checked15 : t15.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,263466641255160),(1219,259592302192803),(1537,256006661920963),(1643,255189686684220)]
theorem checked16 : t16.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,253462775569718),(2173,252742553716063),(2279,252475940370131),(2491,252089431221527)]
theorem checked17 : t17.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,270530562941884),(1003,263556584772463),(1121,261186139330455),(1357,257786267700971)]
theorem checked18 : t18.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,254738034698054),(1829,254068067449345),(2183,252715010657031),(2419,252201055234403)]
theorem checked19 : t19.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,252027576229362),(2773,251810658595470),(3127,251732020731624),(793,269563819246105)]
theorem checked20 : t20.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,262815066318904),(1159,260532670596489),(1403,257276999734969),(1769,254391925880248)]
theorem checked21 : t21.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,253766562294584),(2257,252526826055344),(2501,252075378594888),(2623,251930104837813)]
theorem checked22 : t22.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,251764528590212),(3233,251752525410787),(3599,251939052728360),(871,266997718417392)]
theorem checked23 : t23.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,260870648064494),(1273,258831224032775),(1541,255973073322773),(1943,253537395672860)]
theorem checked24 : t24.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,253034802023837),(2479,252106749608957),(2747,251827134160793),(2881,251759367803828)]
theorem checked25 : t25.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,251734831240765),(3551,251905793903161),(3953,252248497373028),(4087,252390312475425)]
theorem checked26 : t26.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,265523696068754),(1207,259772001229959),(1349,257879148018151),(1633,255260614536330)]
theorem checked27 : t27.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,253095551055928),(2201,252666733464186),(2627,251926115988576),(2911,251749723966382)]
theorem checked28 : t28.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,251728498141183),(3337,251788619212431),(3763,252069347910609),(4189,252505669442577)]
theorem checked29 : t29.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,252675714155906),(4757,253239164161479),(949,264847330403070),(1241,259273072708625)]
theorem checked30 : t30.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,257449467155503),(1679,254944092607971),(2117,252906712531902),(2263,252512726372689)]
theorem checked31 : t31.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,251860491939954),(2993,251732751909037),(3139,251733456671990),(3431,251833461615066)]
theorem checked32 : t32.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,252165889904939),(4307,252646255714569),(4453,252829606203765),(4891,253429526181560)]
theorem checked33 : t33.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,253860662641665)]
theorem checked34 : t34.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r99 := by decide +kernel
theorem costs : ∀ p∈tbl,r99.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r99.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r99.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(1367185583823197:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(244773482003180034138462205517:ℚ)/28410426372254062500000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(165009801449957:ℚ)/429687500000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(84038689748670081:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(193232319975210157:ℚ)/191250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(11950880933000016571:ℚ)/9466875000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(1322651266998034241:ℚ)/862750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(88138889656750855063:ℚ)/49823812500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(201404941292914672507:ℚ)/99932332500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(4344951410603253075929:ℚ)/1912803750000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(1757014530954514178455261:ℚ)/698390732812500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(3686482604987042935174447:ℚ)/1339477610625000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(573751497661608232382921:ℚ)/191742086250000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(4873676314353788178278753:ℚ)/1500977102625000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(2632892359403963063011758611:ℚ)/753899862909375000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(5651961254962912269508245239:ℚ)/1509125264039250000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(2014471555360750630656449811:ℚ)/503244267463437500000000 := by decide +kernel
theorem energy_read : energyWith r99 (readCost tbl)=(2994830385497248755746596155341071931:ℚ)/31644669310471464975000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r99.price≤(r99.fee:ℚ)/shortScale := by
  rw [priceWith_eq r99 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R99

theorem checked99 : r99.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R99.price
  · decide +kernel

namespace R100
def t0 : List (ℕ×ℕ) := [(1,1359991439742096),(13,689866851624031),(17,639285227574539),(19,619403054675357)]
theorem checked0 : t0.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,586721879135616),(29,549529863957875),(31,539321233807858),(37,513284781139492)]
theorem checked1 : t1.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,498866640809836),(43,492346506246704),(47,480454514548845),(53,464973752792246)]
theorem checked2 : t2.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,451712229802047),(61,447695805981967),(67,436658608288851),(71,430031381704672)]
theorem checked3 : t3.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,426908748594933),(221,328240033703053),(247,320917342309180),(323,305010332834362)]
theorem checked4 : t4.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,309339901156551),(391,295130656082253),(437,289909823524513),(377,296926114202863)]
theorem checked5 : t5.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,284676213308379),(551,280230082012592),(667,273416233989636),(403,293673774134296)]
theorem checked6 : t6.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,281967069202458),(589,277735211674131),(713,271274708199665),(899,264742045527500)]
theorem checked7 : t7.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,285710380011865),(629,275399946644390),(703,271718256112639),(851,266163632161615)]
theorem checked8 : t8.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,260664308603780),(1147,259321678099350),(533,281520079104379),(697,271990033914270)]
theorem checked9 : t9.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,268615301887940),(943,263565416057318),(1189,258640585522082),(1271,257455686101686)]
theorem checked10 : t10.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,254789660662567),(559,279680097495654),(731,270504782908175),(817,267269431745264)]
theorem checked11 : t11.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,262448580178457),(1247,257784109623127),(1333,256670646735205),(1591,254186733598327)]
theorem checked12 : t12.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,253046759581586),(611,276416995262053),(799,267891657076192),(893,264911480699427)]
theorem checked13 : t13.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,260509598418854),(1363,256321020548393),(1457,255338033503162),(1739,253186559144596)]
theorem checked14 : t14.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,252230492805996),(2021,251857085181893),(689,272359192586991),(901,264686066081330)]
theorem checked15 : t15.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,262040061240500),(1219,258186059666018),(1537,254619105232679),(1643,253806352170706)]
theorem checked16 : t16.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,252088272430526),(2173,251371657962556),(2279,251106354534745),(2491,250721691489253)]
theorem checked17 : t17.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,269066723969566),(1003,262129531527937),(1121,259771542917711),(1357,256389460918290)]
theorem checked18 : t18.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,253357024829787),(1829,252690488901616),(2183,251344251099479),(2419,250832792038883)]
theorem checked19 : t19.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,250660121117601),(2773,250444135490026),(3127,250365600541622),(793,268105088188324)]
theorem checked20 : t20.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,261391913272546),(1159,259121501759713),(1403,255882845898957),(1769,253012691562042)]
theorem checked21 : t21.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,252390519261328),(2257,251156991827801),(2501,250707703926177),(2623,250563086225015)]
theorem checked22 : t22.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,250398165163750),(3233,250385905450068),(3599,250571139436354),(871,265552533960018)]
theorem checked23 : t23.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,259457706868955),(1273,257428962413838),(1541,254585690589572),(1943,252162515054229)]
theorem checked24 : t24.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,251662451799710),(2479,250738929403514),(2747,250460547382173),(2881,250393019189710)]
theorem checked25 : t25.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,250368377140797),(3551,250538096004556),(3953,250878662994799),(4087,251019623410911)]
theorem checked26 : t26.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,264086283853195),(1207,258364817922184),(1349,256481856969818),(1633,253876914275792)]
theorem checked27 : t27.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,251722896674960),(2201,251296212194992),(2627,250559114812963),(2911,250383399673121)]
theorem checked28 : t28.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,250362160995230),(3337,250421719835887),(3763,250700612243683),(4189,251134291706986)]
theorem checked29 : t29.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,251303329234754),(4757,251863485968751),(949,263413481848544),(1241,257868500677890)]
theorem checked30 : t30.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,256054415333574),(1679,253562023141515),(2117,251535001713842),(2263,251142961058411)]
theorem checked31 : t31.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,250493770403982),(2993,250366444889096),(3139,250367018493067),(3431,250466245981927)]
theorem checked32 : t32.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,250796558864083),(4307,251274044698504),(4453,251456316107192),(4891,252052745699593)]
theorem checked33 : t33.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,252481398635613)]
theorem checked34 : t34.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r100 := by decide +kernel
theorem costs : ∀ p∈tbl,r100.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r100.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r100.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(84999464983881:ℚ)/62500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(824024792153272096284155562719:ℚ)/96158366183013750000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(328240033703053:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(20896301286468771:ℚ)/29218750000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(448440532734158441:ℚ)/446250000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(1981047609663717953:ℚ)/1577812500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(65117211075679097227:ℚ)/42706125000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(219154950980569157243:ℚ)/124559531250000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(1251966718864009683319:ℚ)/624577078125000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(36732105277214497689559:ℚ)/16258831875000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(1201404305674997911836637:ℚ)/480143628808593750000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(183325276353517832429479:ℚ)/66973880531250000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(13314960987875079394289:ℚ)/4473982012500000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(1831183682020808949316013:ℚ)/567035794325000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(1148514131168999187623159:ℚ)/330657834609375000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(2977383236614072070767327:ℚ)/799324822054687500000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(13824435960398012349125521403:ℚ)/3472385445497718750000000 := by decide +kernel
theorem energy_read : energyWith r100 (readCost tbl)=(8191315584274800041248080192032595641:ℚ)/87022840603796528681250000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r100.price≤(r100.fee:ℚ)/shortScale := by
  rw [priceWith_eq r100 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R100

theorem checked100 : r100.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R100.price
  · decide +kernel

namespace R101
def t0 : List (ℕ×ℕ) := [(1,1450837568049270),(13,734616966712244),(17,680430130915722),(19,659118451527002)]
theorem checked0 : t0.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,624069287776648),(29,584149762386235),(31,573185374717220),(37,545205341734176)]
theorem checked1 : t1.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,529699827714212),(43,522685085126177),(47,509885998867915),(53,493213915505676)]
theorem checked2 : t2.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,478921393093933),(61,474590641401146),(67,462684289960866),(71,455531153096746)]
theorem checked3 : t3.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,452159604978290),(221,345063781988372),(247,337045430693007),(323,319564292955779)]
theorem checked4 : t4.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,324332137575642),(391,308650069551436),(437,302859019881420),(377,310637545712781)]
theorem checked5 : t5.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,297033234476694),(551,292064299840245),(667,284403519622805),(403,307035909636516)]
theorem checked6 : t6.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,294007947065318),(589,289266539412935),(713,281981192759422),(899,274530226302525)]
theorem checked7 : t7.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,298186253676069),(629,286640500905409),(703,282483581326234),(851,276161238266420)]
theorem checked8 : t8.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,269809764282270),(1147,268237468264623),(533,293508086534193),(697,282791231189477)]
theorem checked9 : t9.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,278960612244749),(943,273175156685370),(1189,267435330259801),(1271,266031078282163)]
theorem checked10 : t10.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,262814616682027),(559,291448181906507),(731,281108225297220),(817,277425817444841)]
theorem checked11 : t11.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,271884062991177),(1247,266421527941124),(1333,265093409281294),(1591,262071143163782)]
theorem checked12 : t12.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,260638937616183),(611,287785110660957),(799,278135947868424),(893,274724959988905)]
theorem checked13 : t13.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,269629137547652),(1363,264673596754957),(1457,263484576267930),(1739,260816921806423)]
theorem checked14 : t14.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,259581025156648),(2021,259082546895623),(689,283208899560788),(901,274465867416718)]
theorem checked15 : t15.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,271410484090285),(1219,266898071920399),(1537,262605093602133),(1643,261597646506869)]
theorem checked16 : t16.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,259392528990145),(2173,258412369534108),(2279,258029395907114),(2491,257432624858201)]
theorem checked17 : t17.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,279474423385604),(1003,271514267316871),(1121,268765528135408),(1357,264755892801155)]
theorem checked18 : t18.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,261032938653472),(1829,260181534811721),(2183,258373493271172),(2419,257612577448322)]
theorem checked19 : t19.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,257328637462405),(2773,256912268589360),(3127,256578029972856),(793,278379306099841)]
theorem checked20 : t20.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,270657529034198),(1159,268002060598386),(1403,264145278275441),(1769,260595444087900)]
theorem checked21 : t21.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,259791401832648),(2257,258103765000488),(2501,257409314746335),(2623,257155378355799)]
theorem checked22 : t22.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,256793645411383),(3233,256530359799520),(3599,256505452236960),(871,275460885879221)]
theorem checked23 : t23.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,268397282101501),(1273,265999262695808),(1541,262563974998392),(1943,259491119354414)]
theorem checked24 : t24.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,258817480300734),(2479,257461125648943),(2747,256949451100138),(2881,256777993475148)]
theorem checked25 : t25.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,256566405020754),(3551,256498013612436),(3953,256639572263372),(4087,256721204121695)]
theorem checked26 : t26.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,273775628123571),(1207,267109565101831),(1349,264866902988383),(1633,261685774123537)]
theorem checked27 : t27.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,258900249881088),(2201,258305008434895),(2627,257147955077669),(2911,256746125192883)]
theorem checked28 : t28.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,256624214772820),(3337,256502788484524),(3763,256551370312802),(4189,256792759314692)]
theorem checked29 : t29.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,256904508502015),(4757,257309601672296),(949,272999810230985),(1241,266521697339743)]
theorem checked30 : t30.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,264352448448882),(1679,261291370257344),(2117,258641447902926),(2263,258083227221021)]
theorem checked31 : t31.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,257020174711809),(2993,256670130272433),(3139,256571573004230),(3431,256492634403774)]
theorem checked32 : t32.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,256596323839529),(4307,256884692743222),(4453,257010639988939),(4891,257454662506108)]
theorem checked33 : t33.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,257793528451016)]
theorem checked34 : t34.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r101 := by decide +kernel
theorem costs : ∀ p∈tbl,r101.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r101.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r101.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(145083756804927:ℚ)/100000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(6404484885772669296530070437:ℚ)/703663811077500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(86265945497093:ℚ)/214843750000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(87683619813718773:ℚ)/116875000000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(43991072470737163:ℚ)/41835937500000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(6199279371091860139:ℚ)/4733437500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(45207992387843088403:ℚ)/28470750000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(137959865872003095831:ℚ)/75490625000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(519201428720867956907:ℚ)/249830831250000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(9509280041642506776461:ℚ)/4064707968750000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(218411665249072706337197:ℚ)/84420857812500000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(126147647462511325428377:ℚ)/44649253687500000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(4116479991085588823370379:ℚ)/1342194603750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(1488593320342932487001327:ℚ)/447659837625000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(2692836521315151309890298413:ℚ)/753899862909375000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(1925072137532097154431339337:ℚ)/503041754679750000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(9462687769636154842116340477:ℚ)/2314923630331812500000000 := by decide +kernel
theorem energy_read : energyWith r101 (readCost tbl)=(4265428542559101163812905484234359891:ℚ)/43511420301898264340625000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r101.price≤(r101.fee:ℚ)/shortScale := by
  rw [priceWith_eq r101 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R101

theorem checked101 : r101.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R101.price
  · decide +kernel

namespace R102
def t0 : List (ℕ×ℕ) := [(1,1440191000155193),(13,729170162465213),(17,675380928758522),(19,654225771017844)]
theorem checked0 : t0.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,619434198000387),(29,579808320175161),(31,568924634763803),(37,541150639321118)]
theorem checked1 : t1.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,525759360962154),(43,518796312190221),(47,506091567458441),(53,489542413755256)]
theorem checked2 : t2.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,475355311477038),(61,471056509399012),(67,459238010938915),(71,452137665319558)]
theorem checked3 : t3.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,448791002472228),(221,342486437888427),(247,334527370990342),(323,317175477831230)]
theorem checked4 : t4.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,321908073660726),(391,306341932424706),(437,300593679941602),(377,308314718726685)]
theorem checked5 : t5.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,294810937076538),(551,289878701782405),(667,282274468866353),(403,304739702438210)]
theorem checked6 : t6.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,291807995332745),(589,287101598248034),(713,279870010466983),(899,272473951992170)]
theorem checked7 : t7.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,295955438554576),(629,284494943287975),(703,280368693702488),(851,274092953417621)]
theorem checked8 : t8.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,267788210054163),(1147,266227460617515),(533,291311826445987),(697,280674074361944)]
theorem checked9 : t9.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,276871700764665),(943,271128856059987),(1189,265431208705162),(1271,264037252098187)]
theorem checked10 : t10.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,260844312408885),(559,289267133337106),(731,279003480740295),(817,275348216577642)]
theorem checked11 : t11.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,269847260438420),(1247,264424840415295),(1333,263106450099297),(1591,260106258922126)]
theorem checked12 : t12.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,258684466368588),(611,285631105061371),(799,276053114229142),(893,272667252006184)]
theorem checked13 : t13.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,267608910352884),(1363,262689709756280),(1457,261509381376974),(1739,258861158960633)]
theorem checked14 : t14.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,257634211498790),(2021,257139326434105),(689,281088661859098),(901,272410066910636)]
theorem checked15 : t15.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,269377164179847),(1219,264897890765765),(1537,260636317610346),(1643,259636209449824)]
theorem checked16 : t16.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,257447075443548),(2173,256473957546490),(2279,256093715311555),(2491,255501161184497)]
theorem checked17 : t17.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,277381724514614),(1003,269480184260163),(1121,266751643795757),(1357,262771403682464)]
theorem checked18 : t18.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,259075607167921),(1829,258230378879490),(2183,256435359198559),(2419,255679848893332)]
theorem checked19 : t19.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,255397901098462),(2773,254984402292229),(3127,254652336313329),(793,276294679010713)]
theorem checked20 : t20.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,268629744700004),(1159,265993780725567),(1403,262165255223286),(1769,258641288340011)]
theorem checked21 : t21.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,257843068445427),(2257,256167555200841),(2501,255478014363954),(2623,255225846160294)]
theorem checked22 : t22.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,254866575283127),(3233,254604932276921),(3599,254579921024786),(871,273397759050326)]
theorem checked23 : t23.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,266386101341934),(1273,264005669620328),(1541,260595498856683),(1943,257544954612898)]
theorem checked24 : t24.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,256876165241158),(2479,255529462135918),(2747,255021332472580),(2881,254851027125364)]
theorem checked25 : t25.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,254640779283155),(3551,254572574281670),(3953,254712784985458),(4087,254793716511464)]
theorem checked26 : t26.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,271724908450387),(1207,265107833001123),(1349,262881601567076),(1633,259723695779393)]
theorem checked27 : t27.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,256958340288243),(2201,256367363612305),(2627,255218474218282),(2911,254819368953561)]
theorem checked28 : t28.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,254698240724885),(3337,254577481443070),(3763,254625375466074),(4189,254864670151667)]
theorem checked29 : t29.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,254975493791633),(4757,255377304557306),(949,270954799846612),(1241,264524275574987)]
theorem checked30 : t30.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,262370910540830),(1679,259332160734364),(2117,256701395791691),(2263,256147163630241)]
theorem checked31 : t31.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,255091573361188),(2993,254743866778755),(3139,254645917243893),(3431,254567328177605)]
theorem checked32 : t32.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,254669917897224),(4307,254955841199371),(4453,255080756709081),(4891,255521205605947)]
theorem checked33 : t33.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,255857380757328)]
theorem checked34 : t34.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r102 := by decide +kernel
theorem costs : ∀ p∈tbl,r102.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r102.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r102.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(1440191000155193:ℚ)/1000000000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(7528648458322039142825643962801:ℚ)/833372506919452500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(342486437888427:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(8702835815741853:ℚ)/11687500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(77621583240086107:ℚ)/74375000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(559354217633947403:ℚ)/430312500000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(5384357025046130081:ℚ)/3416490000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(150619525875261306553:ℚ)/83039687500000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(5153124521730816231233:ℚ)/2498308312500000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(1936007753578764278131:ℚ)/833786250000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(78906073940919311344557787:ℚ)/30729192243750000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(18412064039491268861963:ℚ)/6566066718750000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(2042807102350095536598161:ℚ)/671097301875000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(7655774175716654199418753:ℚ)/2319691885875000000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(381805412325725011093402819:ℚ)/107699980415625000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(477657505963877219598906671:ℚ)/125760438669937500000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(10836564962455000231037726531:ℚ)/2671065727305937500000000 := by decide +kernel
theorem energy_read : energyWith r102 (readCost tbl)=(28059920875005036199477137640739429:ℚ)/288393837957900675000000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r102.price≤(r102.fee:ℚ)/shortScale := by
  rw [priceWith_eq r102 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R102

theorem checked102 : r102.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R102.price
  · decide +kernel

namespace R103
def t0 : List (ℕ×ℕ) := [(1,1434153188674960),(13,726002394171864),(17,672438600302632),(19,651372393802268)]
theorem checked0 : t0.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t1 : List (ℕ×ℕ) := [(23,616727456135529),(29,577269108044970),(31,566431532168204),(37,538775387979855)]
theorem checked1 : t1.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t2 : List (ℕ×ℕ) := [(41,523449531333625),(43,516516105699315),(47,503865452910189),(53,487386839155571)]
theorem checked2 : t2.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t3 : List (ℕ×ℕ) := [(59,473260279692078),(61,468979835312425),(67,457211837019137),(71,450141852063913)]
theorem checked3 : t3.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t4 : List (ℕ×ℕ) := [(73,446809504752314),(221,340961222886043),(247,333036401625202),(323,315759161347221)]
theorem checked4 : t4.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t5 : List (ℕ×ℕ) := [(299,320471399467316),(391,304972195475511),(437,299248637643103),(377,306936502768842)]
theorem checked5 : t5.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t6 : List (ℕ×ℕ) := [(493,293490715149675),(551,288579624919164),(667,281007926258799),(403,303376850524524)]
theorem checked6 : t6.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t7 : List (ℕ×ℕ) := [(527,290500650589925),(589,285814413928436),(713,278613732041231),(899,271249137979788)]
theorem checked7 : t7.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t8 : List (ℕ×ℕ) := [(481,294630306453528),(629,283218910793520),(703,279110287625174),(851,272861269201312)]
theorem checked8 : t8.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t9 : List (ℕ×ℕ) := [(1073,266583199365107),(1147,265029010481843),(533,290006608433362),(697,279414365061511)]
theorem checked9 : t9.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t10 : List (ℕ×ℕ) := [(779,275628200375897),(943,269909740339504),(1189,264236096438865),(1271,262847965393237)]
theorem checked10 : t10.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t11 : List (ℕ×ℕ) := [(1517,259668251231117),(559,287970676343643),(731,277750897866430),(817,274111198082919)]
theorem checked11 : t11.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t12 : List (ℕ×ℕ) := [(989,268633564642142),(1247,263233936423950),(1333,261921038363531),(1591,258933221280529)]
theorem checked12 : t12.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t13 : List (ℕ×ℕ) := [(1763,257517197929990),(611,284350213233985),(799,274813097644399),(893,271441618358711)]
theorem checked13 : t13.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t14 : List (ℕ×ℕ) := [(1081,266404654435396),(1363,261506028367994),(1457,260330582772641),(1739,257693178409379)]
theorem checked14 : t14.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t15 : List (ℕ×ℕ) := [(1927,256471137303492),(2021,255978198949900),(689,279827182932268),(901,271185523745578)]
theorem checked15 : t15.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t16 : List (ℕ×ℕ) := [(1007,268165453884342),(1219,263705010192096),(1537,259461110147383),(1643,258465088182918)]
theorem checked16 : t16.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t17 : List (ℕ×ℕ) := [(1961,256284740084497),(2173,255315403132135),(2279,254936598884489),(2491,254346207978220)]
theorem checked17 : t17.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t18 : List (ℕ×ℕ) := [(767,276136052414369),(1003,268268038973364),(1121,265550992762952),(1357,261587383333172)]
theorem checked18 : t18.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t19 : List (ℕ×ℕ) := [(1711,257906760272242),(1829,257064932665898),(2183,255276952033517),(2419,254524256613916)]
theorem checked19 : t19.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t20 : List (ℕ×ℕ) := [(2537,254243310053851),(2773,253831178261520),(3127,253499950533705),(793,275053634591805)]
theorem checked20 : t20.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t21 : List (ℕ×ℕ) := [(1037,267421188114363),(1159,264796310866117),(1403,260983746909328),(1769,257474193672324)]
theorem checked21 : t21.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t22 : List (ℕ×ℕ) := [(1891,256679166221751),(2257,255010161903211),(2501,254323142845074),(2623,254071843451252)]
theorem checked22 : t22.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t23 : List (ℕ×ℕ) := [(2867,253713698262127),(3233,253452579747988),(3599,253427106815763),(871,272169026313367)]
theorem checked23 : t23.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t24 : List (ℕ×ℕ) := [(1139,265186985401405),(1273,262816514607448),(1541,259420458790069),(1943,256382233196121)]
theorem checked24 : t24.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t25 : List (ℕ×ℕ) := [(2077,255716062492144),(2479,254374408684294),(2747,253867994203364),(2881,253698193378158)]
theorem checked25 : t25.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t26 : List (ℕ×ℕ) := [(3149,253488407574392),(3551,253419864630760),(3953,253558876099821),(4087,253639267990208)]
theorem checked26 : t26.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t27 : List (ℕ×ℕ) := [(923,270503268806774),(1207,263914074316144),(1349,261697123800992),(1633,258552218438920)]
theorem checked27 : t27.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t28 : List (ℕ×ℕ) := [(2059,255797918437449),(2201,255209215195926),(2627,254064496210405),(2911,253666620968447)]
theorem checked28 : t28.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t29 : List (ℕ×ℕ) := [(3053,253545778240224),(3337,253425082140075),(3763,253472120166743),(4189,253709772941116)]
theorem checked29 : t29.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t30 : List (ℕ×ℕ) := [(4331,253819923304616),(4757,254219436948528),(949,269736420782237),(1241,263332956344997)]
theorem checked30 : t30.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t31 : List (ℕ×ℕ) := [(1387,261188550724514),(1679,258162274632477),(2117,255541968758304),(2263,254989846919115)]
theorem checked31 : t31.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t32 : List (ℕ×ℕ) := [(2701,253938012328716),(2993,253591306935355),(3139,253493539620426),(3431,253414825691516)]
theorem checked32 : t32.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t33 : List (ℕ×ℕ) := [(3869,253516315237880),(4307,253800388215866),(4453,253924567414580),(4891,254362546239556)]
theorem checked33 : t33.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def t34 : List (ℕ×ℕ) := [(5183,254696908324335)]
theorem checked34 : t34.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by decide +kernel
def tbl : List (ℕ×ℕ) := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18 ++ t19 ++ t20 ++ t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29 ++ t30 ++ t31 ++ t32 ++ t33 ++ t34
theorem keys : tbl.map Prod.fst=neededCosts r103 := by decide +kernel
theorem costs : ∀ p∈tbl,r103.cost p.1=(p.2:ℚ)/shortScale := by
  have h : tbl.all (fun p=>decide (r103.cost p.1=(p.2:ℚ)/shortScale))=true := by
    simp only [tbl,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,Bool.true_and]
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)
theorem ps_eq : shortEligible r103.U=[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73] := by decide +kernel
theorem price0 : readCost tbl 1=(17926914858437:ℚ)/12500000000 := by decide +kernel
theorem single_sum : (([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).map (fun p=>ShortBesselRow.localFactor p*readCost tbl p)).sum=(1070804321954968530106777811551:ℚ)/119053215274207500000000000 := by decide +kernel
theorem pair_13 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<13)).map (fun q=>ShortBesselRow.localFactor 13*ShortBesselRow.localFactor q*readCost tbl (13*q))).sum=(0:ℚ)/1 := by decide +kernel
theorem pair_17 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<17)).map (fun q=>ShortBesselRow.localFactor 17*ShortBesselRow.localFactor q*readCost tbl (17*q))).sum=(340961222886043:ℚ)/859375000000 := by decide +kernel
theorem pair_19 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<19)).map (fun q=>ShortBesselRow.localFactor 19*ShortBesselRow.localFactor q*readCost tbl (19*q))).sum=(231658084270683:ℚ)/312500000000 := by decide +kernel
theorem pair_23 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<23)).map (fun q=>ShortBesselRow.localFactor 23*ShortBesselRow.localFactor q*readCost tbl (23*q))).sum=(154549319168485099:ℚ)/148750000000000 := by decide +kernel
theorem pair_29 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<29)).map (fun q=>ShortBesselRow.localFactor 29*ShortBesselRow.localFactor q*readCost tbl (29*q))).sum=(816711762420543461:ℚ)/631125000000000 := by decide +kernel
theorem pair_31 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<31)).map (fun q=>ShortBesselRow.localFactor 31*ShortBesselRow.localFactor q*readCost tbl (31*q))).sum=(8933693736894498113:ℚ)/5694150000000000 := by decide +kernel
theorem pair_37 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<37)).map (fun q=>ShortBesselRow.localFactor 37*ShortBesselRow.localFactor q*readCost tbl (37*q))).sum=(899658937815592080047:ℚ)/498238125000000000 := by decide +kernel
theorem pair_41 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<41)).map (fun q=>ShortBesselRow.localFactor 41*ShortBesselRow.localFactor q*readCost tbl (41*q))).sum=(142498857939040612433:ℚ)/69397453125000000 := by decide +kernel
theorem pair_43 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<43)).map (fun q=>ShortBesselRow.localFactor 43*ShortBesselRow.localFactor q*readCost tbl (43*q))).sum=(305547322543107385981:ℚ)/132185625000000000 := by decide +kernel
theorem pair_47 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<47)).map (fun q=>ShortBesselRow.localFactor 47*ShortBesselRow.localFactor q*readCost tbl (47*q))).sum=(7855080300213003644191057:ℚ)/3072919224375000000000 := by decide +kernel
theorem pair_53 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<53)).map (fun q=>ShortBesselRow.localFactor 53*ShortBesselRow.localFactor q*readCost tbl (53*q))).sum=(534161811032737196124613:ℚ)/191353944375000000000 := by decide +kernel
theorem pair_59 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<59)).map (fun q=>ShortBesselRow.localFactor 59*ShortBesselRow.localFactor q*readCost tbl (59*q))).sum=(4067184018830228113334977:ℚ)/1342194603750000000000 := by decide +kernel
theorem pair_61 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<61)).map (fun q=>ShortBesselRow.localFactor 61*ShortBesselRow.localFactor q*readCost tbl (61*q))).sum=(245127045883175603239817:ℚ)/74609972937500000000 := by decide +kernel
theorem pair_67 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<67)).map (fun q=>ShortBesselRow.localFactor 67*ShortBesselRow.localFactor q*readCost tbl (67*q))).sum=(177371123277211759283662271:ℚ)/50259990860625000000000 := by decide +kernel
theorem pair_71 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<71)).map (fun q=>ShortBesselRow.localFactor 71*ShortBesselRow.localFactor q*readCost tbl (71*q))).sum=(146307376744697782379633453:ℚ)/38695519590750000000000 := by decide +kernel
theorem pair_73 : ((([13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]:List ℕ).filter (fun q=>q<73)).map (fun q=>ShortBesselRow.localFactor 73*ShortBesselRow.localFactor q*readCost tbl (73*q))).sum=(46746164504772769831868709079:ℚ)/11574618151659062500000000 := by decide +kernel
theorem energy_read : energyWith r103 (readCost tbl)=(3371704228505791854517847784052852451:ℚ)/34809136241518611472500000000000 := by
  unfold energyWith
  dsimp only
  rw [ps_eq,price0,single_sum]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pair_13,pair_17,pair_19,pair_23,pair_29,pair_31,pair_37,pair_41,pair_43,pair_47,pair_53,pair_59,pair_61,pair_67,pair_71,pair_73] <;> norm_num
theorem price : r103.price≤(r103.fee:ℚ)/shortScale := by
  rw [priceWith_eq r103 tbl keys costs]
  unfold priceWith
  rw [energy_read]
  decide +kernel
end R103

theorem checked103 : r103.good := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact R103.price
  · decide +kernel

def rows : List ShortBesselRow := [r96,r97,r98,r99,r100,r101,r102,r103]

theorem checked : rows.all (fun r=>decide r.good)=true := by
  simp only [rows,List.all_cons,List.all_nil,checked96,checked97,checked98,checked99,checked100,checked101,checked102,checked103,decide_true,Bool.true_and]
end G12
end Second.Early.ShortBesselRows
