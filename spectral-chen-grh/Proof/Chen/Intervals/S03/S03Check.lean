import Chen.Intervals.S03.S03Fast
namespace SignedReflection.Reciprocal.Micro
set_option maxHeartbeats 56000000
set_option maxRecDepth 100000
set_option Elab.async false

private def part0_0 : List Row := [
  ⟨8400,8425,40,116,1242005787⟩,
  ⟨8425,8450,40,116,1280737934⟩,
  ⟨8450,8475,40,116,1319902940⟩]
private def part0_1 : List Row := [
  ⟨8475,8500,40,116,1359464303⟩,
  ⟨8500,8525,40,116,1399416423⟩,
  ⟨8525,8550,40,116,1439742664⟩]
private def part0_2 : List Row := [
  ⟨8550,8575,40,116,1480461970⟩,
  ⟨8575,8600,40,116,1521537866⟩,
  ⟨8600,8625,40,118,1366326252⟩]
private def part0_3 : List Row := [
  ⟨8625,8650,40,119,1296308764⟩,
  ⟨8650,8675,40,119,1334919648⟩,
  ⟨8675,8700,40,119,1373921880⟩]
private def part0_4 : List Row := [
  ⟨8700,8725,40,120,1341727474⟩]
def sheet0 := part0_0 ++ part0_1 ++ part0_2 ++ part0_3 ++ part0_4

private def part1_0 : List Row := [
  ⟨8725,8750,40,120,1380648089⟩,
  ⟨8750,8775,40,121,1332049309⟩,
  ⟨8775,8800,40,121,1370671192⟩]
private def part1_1 : List Row := [
  ⟨8800,8825,40,121,1409664615⟩,
  ⟨8825,8850,40,122,1358794207⟩,
  ⟨8850,8875,40,122,1397448957⟩]
private def part1_2 : List Row := [
  ⟨8875,8900,40,122,1436458510⟩,
  ⟨8900,8925,40,123,1371637817⟩,
  ⟨8925,8950,40,123,1410173780⟩]
private def part1_3 : List Row := [
  ⟨8950,8975,40,123,1449077141⟩,
  ⟨8975,9000,40,124,1413791104⟩,
  ⟨9000,9025,40,124,1452567787⟩]
private def part1_4 : List Row := [
  ⟨9025,9050,40,124,1491692364⟩]
def sheet1 := part1_0 ++ part1_1 ++ part1_2 ++ part1_3 ++ part1_4

private def part2_0 : List Row := [
  ⟨9050,9075,40,125,1427316632⟩,
  ⟨9075,9100,40,125,1465975213⟩,
  ⟨9100,9125,40,125,1504974141⟩]
private def part2_1 : List Row := [
  ⟨9125,9150,40,126,1466175195⟩,
  ⟨9150,9175,40,126,1504996821⟩,
  ⟨9175,9200,40,126,1544155765⟩]
private def part2_2 : List Row := [
  ⟨9200,9225,40,127,1476104665⟩,
  ⟨9225,9250,40,127,1514781362⟩,
  ⟨9250,9275,40,127,1553780666⟩]
private def part2_3 : List Row := [
  ⟨9275,9300,40,128,1501157752⟩,
  ⟨9300,9325,40,128,1539848494⟩,
  ⟨9325,9350,40,128,1578854691⟩]
private def part2_4 : List Row := [
  ⟨9350,9375,40,129,1532472846⟩]
def sheet2 := part2_0 ++ part2_1 ++ part2_2 ++ part2_3 ++ part2_4

private def part3_0 : List Row := [
  ⟨9375,9400,40,129,1571238488⟩,
  ⟨9400,9425,40,129,1610308570⟩,
  ⟨9425,9450,40,130,1567440783⟩]
private def part3_1 : List Row := [
  ⟨9450,9475,40,130,1606305724⟩,
  ⟨9475,9500,40,131,1554734448⟩,
  ⟨9500,9525,40,131,1593417231⟩]
private def part3_2 : List Row := [
  ⟨9525,9550,40,131,1632413145⟩,
  ⟨9550,9575,40,132,1577409621⟩,
  ⟨9575,9600,40,132,1616114417⟩]
private def part3_3 : List Row := [
  ⟨9600,9650,45,132,1660449050⟩,
  ⟨9650,9700,45,133,1643164952⟩,
  ⟨9700,9750,45,134,1639420299⟩]
private def part3_4 : List Row := [
  ⟨9750,9800,45,134,1722212699⟩]
def sheet3 := part3_0 ++ part3_1 ++ part3_2 ++ part3_3 ++ part3_4

private def part4_0 : List Row := [
  ⟨9800,9850,45,135,1702338242⟩,
  ⟨9850,9900,45,136,1690240757⟩,
  ⟨9900,9950,45,136,1773266451⟩]
private def part4_1 : List Row := [
  ⟨9950,10000,45,137,1761019717⟩,
  ⟨10000,10050,45,138,1745146640⟩,
  ⟨10050,10100,45,138,1828281310⟩]
private def part4_2 : List Row := [
  ⟨10100,10150,45,139,1817314370⟩,
  ⟨10150,10200,45,140,1804607552⟩,
  ⟨10200,10250,45,141,1792294864⟩]
private def part4_3 : List Row := [
  ⟨10250,10300,45,141,1875526397⟩,
  ⟨10300,10350,45,142,1856626794⟩,
  ⟨10350,10400,45,143,1856840112⟩]
private def part4_4 : List Row := [
  ⟨10400,10450,45,143,1940494942⟩]
def sheet4 := part4_0 ++ part4_1 ++ part4_2 ++ part4_3 ++ part4_4

private def part5_0 : List Row := [
  ⟨10450,10500,45,144,1914178835⟩,
  ⟨10500,10550,45,145,1909782758⟩,
  ⟨10550,10600,45,145,1992957819⟩]
private def part5_1 : List Row := [
  ⟨10600,10650,45,146,1973150169⟩,
  ⟨10650,10700,45,147,1956505257⟩,
  ⟨10700,10750,45,147,2039504516⟩]
private def part5_2 : List Row := [
  ⟨10750,10800,45,148,2026469190⟩,
  ⟨10800,10850,47,149,1946032733⟩,
  ⟨10850,10900,47,149,2030138010⟩]
private def part5_3 : List Row := [
  ⟨10900,10950,47,150,2028430979⟩,
  ⟨10950,11000,47,151,2006714279⟩,
  ⟨11000,11050,47,152,1991849420⟩]
private def part5_4 : List Row := [
  ⟨11050,11100,47,152,2075362879⟩]
def sheet5 := part5_0 ++ part5_1 ++ part5_2 ++ part5_3 ++ part5_4

private def part6_0 : List Row := [
  ⟨11100,11150,47,153,2059497927⟩,
  ⟨11150,11200,47,154,2045416248⟩,
  ⟨11200,11250,47,154,2128728332⟩]
private def part6_1 : List Row := [
  ⟨11250,11300,47,155,2112164617⟩,
  ⟨11300,11350,47,156,2104672891⟩,
  ⟨11350,11400,47,156,2187826881⟩]
private def part6_2 : List Row := [
  ⟨11400,11450,47,157,2176000961⟩,
  ⟨11450,11500,47,158,2167948454⟩,
  ⟨11500,11550,47,158,2251293984⟩]
private def part6_3 : List Row := [
  ⟨11550,11600,47,159,2236984270⟩,
  ⟨11600,11650,50,160,2157499006⟩,
  ⟨11650,11700,47,165,1864081471⟩]
private def part6_4 : List Row := [
  ⟨11700,11750,47,166,1836842269⟩]
def sheet6 := part6_0 ++ part6_1 ++ part6_2 ++ part6_3 ++ part6_4

private def part7_0 : List Row := [
  ⟨11750,11800,47,166,1898483722⟩,
  ⟨11800,11850,47,167,1869862999⟩,
  ⟨11850,11900,47,168,1841417188⟩]
private def part7_1 : List Row := [
  ⟨11900,11950,47,169,1816146940⟩,
  ⟨11950,12000,47,169,1878175946⟩,
  ⟨12000,12050,47,170,1852854385⟩]
private def part7_2 : List Row := [
  ⟨12050,12100,50,170,1876616925⟩,
  ⟨12100,12150,50,170,1941351582⟩,
  ⟨12150,12200,50,172,1826692026⟩]
private def part7_3 : List Row := [
  ⟨12200,12250,50,172,1885491079⟩,
  ⟨12250,12300,50,173,1859588153⟩,
  ⟨12300,12350,50,174,1832679836⟩]
private def part7_4 : List Row := [
  ⟨12350,12400,50,175,1807195963⟩]
def sheet7 := part7_0 ++ part7_1 ++ part7_2 ++ part7_3 ++ part7_4

private def part8_0 : List Row := [
  ⟨12400,12450,50,175,1865876349⟩,
  ⟨12450,12500,50,176,1840327456⟩,
  ⟨12500,12550,50,177,1815473532⟩]
private def part8_1 : List Row := [
  ⟨12550,12600,50,178,1790984809⟩,
  ⟨12600,12650,50,178,1846331621⟩,
  ⟨12650,12700,50,179,1822217671⟩]
private def part8_2 : List Row := [
  ⟨12700,12750,50,180,1797846902⟩,
  ⟨12750,12800,50,181,1774701954⟩,
  ⟨12800,12850,50,182,1752042784⟩]
private def part8_3 : List Row := [
  ⟨12850,12900,50,182,1807064412⟩,
  ⟨12900,12950,50,183,1786777165⟩,
  ⟨12950,13000,50,184,1764857489⟩]
private def part8_4 : List Row := [
  ⟨13000,13050,50,184,1820318726⟩]
def sheet8 := part8_0 ++ part8_1 ++ part8_2 ++ part8_3 ++ part8_4

private def part9_0 : List Row := [
  ⟨13050,13100,50,185,1799210573⟩,
  ⟨13100,13150,54,185,1791957420⟩,
  ⟨13150,13200,54,187,1690604286⟩]
private def part9_1 : List Row := [
  ⟨13200,13250,54,187,1743624481⟩,
  ⟨13250,13300,54,187,1797204324⟩,
  ⟨13300,13350,54,188,1775872825⟩]
private def part9_2 : List Row := [
  ⟨13350,13400,54,189,1754740850⟩,
  ⟨13400,13450,54,189,1806436497⟩,
  ⟨13450,13500,54,190,1784294607⟩]
private def part9_3 : List Row := [
  ⟨13500,13550,54,191,1763560151⟩,
  ⟨13550,13600,54,192,1742422378⟩,
  ⟨13600,13650,54,192,1794057355⟩]
private def part9_4 : List Row := [
  ⟨13650,13700,54,193,1775339188⟩]
def sheet9 := part9_0 ++ part9_1 ++ part9_2 ++ part9_3 ++ part9_4

private def part10_0 : List Row := [
  ⟨13700,13750,54,194,1757084136⟩,
  ⟨13750,13800,54,195,1738013388⟩,
  ⟨13800,13850,56,195,1758826394⟩]
private def part10_1 : List Row := [
  ⟨13850,13900,56,196,1739175980⟩,
  ⟨13900,13950,56,196,1789639533⟩,
  ⟨13950,14000,56,197,1770334324⟩]
private def part10_2 : List Row := [
  ⟨14000,14050,56,198,1751590013⟩,
  ⟨14050,14100,56,198,1802779844⟩,
  ⟨14100,14150,56,199,1784672706⟩]
private def part10_3 : List Row := [
  ⟨14150,14200,56,200,1766858180⟩,
  ⟨14200,14250,56,201,1749925728⟩,
  ⟨14250,14300,56,202,1734388823⟩]
private def part10_4 : List Row := [
  ⟨14300,14350,59,202,1754311724⟩]
def sheet10 := part10_0 ++ part10_1 ++ part10_2 ++ part10_3 ++ part10_4

private def part11_0 : List Row := [
  ⟨14350,14400,59,202,1803849766⟩,
  ⟨14400,14450,59,203,1786573767⟩,
  ⟨14450,14500,59,204,1768849772⟩]
private def part11_1 : List Row := [
  ⟨14500,14550,59,205,1752445917⟩,
  ⟨14550,14600,59,206,1737106853⟩,
  ⟨14600,14650,59,206,1786233866⟩]
private def part11_2 : List Row := [
  ⟨14650,14700,59,207,1770975249⟩,
  ⟨14700,14750,59,208,1755985044⟩,
  ⟨14750,14800,61,207,1812434122⟩]
private def part11_3 : List Row := [
  ⟨14800,14850,61,208,1794356038⟩,
  ⟨14850,14900,61,209,1780654668⟩,
  ⟨14900,14950,61,210,1781709699⟩]
private def part11_4 : List Row := [
  ⟨14950,15000,61,211,1765088409⟩]
def sheet11 := part11_0 ++ part11_1 ++ part11_2 ++ part11_3 ++ part11_4

private def part12_0 : List Row := [
  ⟨15000,15050,61,212,1748054542⟩,
  ⟨15050,15100,61,212,1795649090⟩,
  ⟨15100,15150,61,213,1779832381⟩]
private def part12_1 : List Row := [
  ⟨15150,15200,61,214,1764514718⟩,
  ⟨15200,15250,61,214,1812426087⟩,
  ⟨15250,15300,61,215,1797119523⟩]
private def part12_2 : List Row := [
  ⟨15300,15350,65,215,1790937904⟩,
  ⟨15350,15400,65,215,1837752819⟩,
  ⟨15400,15450,65,216,1821133081⟩]
private def part12_3 : List Row := [
  ⟨15450,15500,65,217,1805067886⟩,
  ⟨15500,15550,65,218,1789427276⟩,
  ⟨15550,15600,65,218,1836122231⟩]
private def part12_4 : List Row := [
  ⟨15600,15650,65,219,1820901283⟩]
def sheet12 := part12_0 ++ part12_1 ++ part12_2 ++ part12_3 ++ part12_4

private def part13_0 : List Row := [
  ⟨15650,15700,65,220,1806094750⟩,
  ⟨15700,15750,65,221,1791645372⟩,
  ⟨15750,15800,65,222,1777593664⟩]
private def part13_1 : List Row := [
  ⟨15800,15850,65,222,1823951623⟩,
  ⟨15850,15900,67,222,1822257039⟩,
  ⟨15900,15950,67,223,1807161763⟩]
private def part13_2 : List Row := [
  ⟨15950,16000,67,224,1792480406⟩,
  ⟨16000,16050,67,225,1778158061⟩,
  ⟨16050,16100,67,225,1823484464⟩]
private def part13_3 : List Row := [
  ⟨16100,16150,67,226,1809365502⟩,
  ⟨16150,16200,67,227,1795693244⟩,
  ⟨16200,16250,68,227,1818601552⟩]
private def part13_4 : List Row := [
  ⟨16250,16300,68,228,1804656832⟩]
def sheet13 := part13_0 ++ part13_1 ++ part13_2 ++ part13_3 ++ part13_4

private def part14_0 : List Row := [
  ⟨16300,16350,68,229,1791048486⟩,
  ⟨16350,16400,68,230,1777816056⟩,
  ⟨16400,16450,68,230,1822501744⟩]
private def part14_1 : List Row := [
  ⟨16450,16500,68,231,1809301317⟩,
  ⟨16500,16550,68,232,1796581828⟩,
  ⟨16550,16600,69,232,1797085292⟩]
private def part14_2 : List Row := [
  ⟨16600,16650,69,233,1783768448⟩,
  ⟨16650,16700,69,234,1770582690⟩,
  ⟨16700,16750,69,234,1814835209⟩]
private def part14_3 : List Row := [
  ⟨16750,16800,69,235,1801587821⟩,
  ⟨16800,16850,69,236,1788936045⟩,
  ⟨16850,16900,69,237,1776677595⟩]
private def part14_4 : List Row := [
  ⟨16900,16950,69,238,1764678393⟩]
def sheet14 := part14_0 ++ part14_1 ++ part14_2 ++ part14_3 ++ part14_4

def testRows := sheet0 ++ sheet1 ++ sheet2 ++ sheet3 ++ sheet4 ++ sheet5 ++ sheet6 ++ sheet7 ++ sheet8 ++ sheet9 ++ sheet10 ++ sheet11 ++ sheet12 ++ sheet13 ++ sheet14

private theorem check0_0 : part0_0.all Row.rapid = true := by decide +kernel
private theorem check0_1 : part0_1.all Row.rapid = true := by decide +kernel
private theorem check0_2 : part0_2.all Row.rapid = true := by decide +kernel
private theorem check0_3 : part0_3.all Row.rapid = true := by decide +kernel
private theorem check0_4 : part0_4.all Row.rapid = true := by decide +kernel
theorem paid0 : sheet0.all Row.paid = true := by
  have hh : sheet0.all Row.rapid = true := by
    simp only [sheet0,List.all_append,Bool.true_and,check0_0,check0_1,check0_2,check0_3,check0_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check1_0 : part1_0.all Row.rapid = true := by decide +kernel
private theorem check1_1 : part1_1.all Row.rapid = true := by decide +kernel
private theorem check1_2 : part1_2.all Row.rapid = true := by decide +kernel
private theorem check1_3 : part1_3.all Row.rapid = true := by decide +kernel
private theorem check1_4 : part1_4.all Row.rapid = true := by decide +kernel
theorem paid1 : sheet1.all Row.paid = true := by
  have hh : sheet1.all Row.rapid = true := by
    simp only [sheet1,List.all_append,Bool.true_and,check1_0,check1_1,check1_2,check1_3,check1_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check2_0 : part2_0.all Row.rapid = true := by decide +kernel
private theorem check2_1 : part2_1.all Row.rapid = true := by decide +kernel
private theorem check2_2 : part2_2.all Row.rapid = true := by decide +kernel
private theorem check2_3 : part2_3.all Row.rapid = true := by decide +kernel
private theorem check2_4 : part2_4.all Row.rapid = true := by decide +kernel
theorem paid2 : sheet2.all Row.paid = true := by
  have hh : sheet2.all Row.rapid = true := by
    simp only [sheet2,List.all_append,Bool.true_and,check2_0,check2_1,check2_2,check2_3,check2_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check3_0 : part3_0.all Row.rapid = true := by decide +kernel
private theorem check3_1 : part3_1.all Row.rapid = true := by decide +kernel
private theorem check3_2 : part3_2.all Row.rapid = true := by decide +kernel
private theorem check3_3 : part3_3.all Row.rapid = true := by decide +kernel
private theorem check3_4 : part3_4.all Row.rapid = true := by decide +kernel
theorem paid3 : sheet3.all Row.paid = true := by
  have hh : sheet3.all Row.rapid = true := by
    simp only [sheet3,List.all_append,Bool.true_and,check3_0,check3_1,check3_2,check3_3,check3_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check4_0 : part4_0.all Row.rapid = true := by decide +kernel
private theorem check4_1 : part4_1.all Row.rapid = true := by decide +kernel
private theorem check4_2 : part4_2.all Row.rapid = true := by decide +kernel
private theorem check4_3 : part4_3.all Row.rapid = true := by decide +kernel
private theorem check4_4 : part4_4.all Row.rapid = true := by decide +kernel
theorem paid4 : sheet4.all Row.paid = true := by
  have hh : sheet4.all Row.rapid = true := by
    simp only [sheet4,List.all_append,Bool.true_and,check4_0,check4_1,check4_2,check4_3,check4_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check5_0 : part5_0.all Row.rapid = true := by decide +kernel
private theorem check5_1 : part5_1.all Row.rapid = true := by decide +kernel
private theorem check5_2 : part5_2.all Row.rapid = true := by decide +kernel
private theorem check5_3 : part5_3.all Row.rapid = true := by decide +kernel
private theorem check5_4 : part5_4.all Row.rapid = true := by decide +kernel
theorem paid5 : sheet5.all Row.paid = true := by
  have hh : sheet5.all Row.rapid = true := by
    simp only [sheet5,List.all_append,Bool.true_and,check5_0,check5_1,check5_2,check5_3,check5_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check6_0 : part6_0.all Row.rapid = true := by decide +kernel
private theorem check6_1 : part6_1.all Row.rapid = true := by decide +kernel
private theorem check6_2 : part6_2.all Row.rapid = true := by decide +kernel
private theorem check6_3 : part6_3.all Row.rapid = true := by decide +kernel
private theorem check6_4 : part6_4.all Row.rapid = true := by decide +kernel
theorem paid6 : sheet6.all Row.paid = true := by
  have hh : sheet6.all Row.rapid = true := by
    simp only [sheet6,List.all_append,Bool.true_and,check6_0,check6_1,check6_2,check6_3,check6_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check7_0 : part7_0.all Row.rapid = true := by decide +kernel
private theorem check7_1 : part7_1.all Row.rapid = true := by decide +kernel
private theorem check7_2 : part7_2.all Row.rapid = true := by decide +kernel
private theorem check7_3 : part7_3.all Row.rapid = true := by decide +kernel
private theorem check7_4 : part7_4.all Row.rapid = true := by decide +kernel
theorem paid7 : sheet7.all Row.paid = true := by
  have hh : sheet7.all Row.rapid = true := by
    simp only [sheet7,List.all_append,Bool.true_and,check7_0,check7_1,check7_2,check7_3,check7_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check8_0 : part8_0.all Row.rapid = true := by decide +kernel
private theorem check8_1 : part8_1.all Row.rapid = true := by decide +kernel
private theorem check8_2 : part8_2.all Row.rapid = true := by decide +kernel
private theorem check8_3 : part8_3.all Row.rapid = true := by decide +kernel
private theorem check8_4 : part8_4.all Row.rapid = true := by decide +kernel
theorem paid8 : sheet8.all Row.paid = true := by
  have hh : sheet8.all Row.rapid = true := by
    simp only [sheet8,List.all_append,Bool.true_and,check8_0,check8_1,check8_2,check8_3,check8_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check9_0 : part9_0.all Row.rapid = true := by decide +kernel
private theorem check9_1 : part9_1.all Row.rapid = true := by decide +kernel
private theorem check9_2 : part9_2.all Row.rapid = true := by decide +kernel
private theorem check9_3 : part9_3.all Row.rapid = true := by decide +kernel
private theorem check9_4 : part9_4.all Row.rapid = true := by decide +kernel
theorem paid9 : sheet9.all Row.paid = true := by
  have hh : sheet9.all Row.rapid = true := by
    simp only [sheet9,List.all_append,Bool.true_and,check9_0,check9_1,check9_2,check9_3,check9_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check10_0 : part10_0.all Row.rapid = true := by decide +kernel
private theorem check10_1 : part10_1.all Row.rapid = true := by decide +kernel
private theorem check10_2 : part10_2.all Row.rapid = true := by decide +kernel
private theorem check10_3 : part10_3.all Row.rapid = true := by decide +kernel
private theorem check10_4 : part10_4.all Row.rapid = true := by decide +kernel
theorem paid10 : sheet10.all Row.paid = true := by
  have hh : sheet10.all Row.rapid = true := by
    simp only [sheet10,List.all_append,Bool.true_and,check10_0,check10_1,check10_2,check10_3,check10_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check11_0 : part11_0.all Row.rapid = true := by decide +kernel
private theorem check11_1 : part11_1.all Row.rapid = true := by decide +kernel
private theorem check11_2 : part11_2.all Row.rapid = true := by decide +kernel
private theorem check11_3 : part11_3.all Row.rapid = true := by decide +kernel
private theorem check11_4 : part11_4.all Row.rapid = true := by decide +kernel
theorem paid11 : sheet11.all Row.paid = true := by
  have hh : sheet11.all Row.rapid = true := by
    simp only [sheet11,List.all_append,Bool.true_and,check11_0,check11_1,check11_2,check11_3,check11_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check12_0 : part12_0.all Row.rapid = true := by decide +kernel
private theorem check12_1 : part12_1.all Row.rapid = true := by decide +kernel
private theorem check12_2 : part12_2.all Row.rapid = true := by decide +kernel
private theorem check12_3 : part12_3.all Row.rapid = true := by decide +kernel
private theorem check12_4 : part12_4.all Row.rapid = true := by decide +kernel
theorem paid12 : sheet12.all Row.paid = true := by
  have hh : sheet12.all Row.rapid = true := by
    simp only [sheet12,List.all_append,Bool.true_and,check12_0,check12_1,check12_2,check12_3,check12_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check13_0 : part13_0.all Row.rapid = true := by decide +kernel
private theorem check13_1 : part13_1.all Row.rapid = true := by decide +kernel
private theorem check13_2 : part13_2.all Row.rapid = true := by decide +kernel
private theorem check13_3 : part13_3.all Row.rapid = true := by decide +kernel
private theorem check13_4 : part13_4.all Row.rapid = true := by decide +kernel
theorem paid13 : sheet13.all Row.paid = true := by
  have hh : sheet13.all Row.rapid = true := by
    simp only [sheet13,List.all_append,Bool.true_and,check13_0,check13_1,check13_2,check13_3,check13_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

private theorem check14_0 : part14_0.all Row.rapid = true := by decide +kernel
private theorem check14_1 : part14_1.all Row.rapid = true := by decide +kernel
private theorem check14_2 : part14_2.all Row.rapid = true := by decide +kernel
private theorem check14_3 : part14_3.all Row.rapid = true := by decide +kernel
private theorem check14_4 : part14_4.all Row.rapid = true := by decide +kernel
theorem paid14 : sheet14.all Row.paid = true := by
  have hh : sheet14.all Row.rapid = true := by
    simp only [sheet14,List.all_append,Bool.true_and,check14_0,check14_1,check14_2,check14_3,check14_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))


theorem testRows_paid : testRows.all Row.paid = true := by
  simp only [testRows,List.all_append,Bool.true_and,paid0,paid1,paid2,paid3,paid4,paid5,paid6,paid7,paid8,paid9,paid10,paid11,paid12,paid13,paid14]

#print axioms testRows_paid
end SignedReflection.Reciprocal.Micro
