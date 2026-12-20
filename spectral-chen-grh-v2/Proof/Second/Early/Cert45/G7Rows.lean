import Second.Early.Cert45.G7Rows0
import Second.Early.Cert45.G7Rows1
import Second.Early.Cert45.G7Rows2
import Second.Early.Cert45.G7Rows3
namespace Second.Early.Cert45.G7
theorem checked_rows : g.rows.all (fun r => checkActualRow45 r env_mark env_plain)=true := by
  change [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31].all (fun r => checkActualRow45 r env_mark env_plain)=true
  simp only [List.all_cons,List.all_nil,checkedRow0,checkedRow1,checkedRow2,checkedRow3,checkedRow4,checkedRow5,checkedRow6,checkedRow7,checkedRow8,checkedRow9,checkedRow10,checkedRow11,checkedRow12,checkedRow13,checkedRow14,checkedRow15,checkedRow16,checkedRow17,checkedRow18,checkedRow19,checkedRow20,checkedRow21,checkedRow22,checkedRow23,checkedRow24,checkedRow25,checkedRow26,checkedRow27,checkedRow28,checkedRow29,checkedRow30,checkedRow31,Bool.true_and]
end Second.Early.Cert45.G7
