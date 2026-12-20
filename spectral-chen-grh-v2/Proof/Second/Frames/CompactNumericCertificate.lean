import Second.Frames.CompactNumericData00
import Second.Frames.CompactNumericData01
import Second.Frames.CompactNumericData02
import Second.Frames.CompactNumericData03
import Second.Frames.CompactNumericData04
import Second.Frames.CompactNumericData05
import Second.Frames.CompactNumericData06
import Second.Frames.CompactNumericData07
import Second.Frames.CompactNumericData08
import Second.Frames.CompactNumericData09
import Second.Frames.CompactNumericData10

/-! The complete directed compact F3 certificate with exact cell coverage. -/
namespace Second.Frames.CompactPrincipal
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def numericRows : List NumericRow :=
  numericData00 ++ numericData01 ++ numericData02 ++ numericData03 ++ numericData04 ++ numericData05 ++ numericData06 ++ numericData07 ++ numericData08 ++ numericData09 ++ numericData10 ++ numericData11 ++ numericData12 ++ numericData13 ++ numericData14 ++ numericData15 ++ numericData16 ++ numericData17 ++ numericData18 ++ numericData19 ++ numericData20 ++ numericData21 ++ numericData22 ++ numericData23 ++ numericData24 ++ numericData25 ++ numericData26 ++ numericData27 ++ numericData28 ++ numericData29 ++ numericData30 ++ numericData31 ++ numericData32 ++ numericData33 ++ numericData34 ++ numericData35 ++ numericData36 ++ numericData37 ++ numericData38 ++ numericData39 ++ numericData40

theorem numericRows_checked : numericRows.all (fun r=>decide r.good)=true := by
  simp only [numericRows,List.all_append,numericData00_checked,numericData01_checked,numericData02_checked,numericData03_checked,numericData04_checked,numericData05_checked,numericData06_checked,numericData07_checked,numericData08_checked,numericData09_checked,numericData10_checked,numericData11_checked,numericData12_checked,numericData13_checked,numericData14_checked,numericData15_checked,numericData16_checked,numericData17_checked,numericData18_checked,numericData19_checked,numericData20_checked,numericData21_checked,numericData22_checked,numericData23_checked,numericData24_checked,numericData25_checked,numericData26_checked,numericData27_checked,numericData28_checked,numericData29_checked,numericData30_checked,numericData31_checked,numericData32_checked,numericData33_checked,numericData34_checked,numericData35_checked,numericData36_checked,numericData37_checked,numericData38_checked,numericData39_checked,numericData40_checked,Bool.true_and]

theorem numericRows_keys : numericRows.map NumericRow.key = cells.map (fun r=>(r.lo,r.hi,r.iz,r.iy)) := by
  decide +kernel

theorem numericRows_member {r : NumericRow} (hr : r∈numericRows) : r.good :=
  of_decide_eq_true (List.all_eq_true.mp numericRows_checked r hr)

theorem numericRows_cover {L : ℝ} (hL : 106≤L) (hL' : L≤4600) :
    ∃ r∈numericRows,(r.lo:ℝ)/256≤L ∧ L≤(r.hi:ℝ)/256 := by
  obtain ⟨c,hc,ha,hb,hparent⟩:=subcell_cover hL hL'
  have hh : (c.lo,c.hi,c.iz,c.iy)∈cells.map (fun r=>(r.lo,r.hi,r.iz,r.iy)) := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [←numericRows_keys] at hh
  obtain ⟨r,hr,he⟩:=List.mem_map.mp hh
  have h1 : r.lo=c.lo := congrArg Prod.fst he
  have h2 : r.hi=c.hi := congrArg (fun t=>t.2.1) he
  exact ⟨r,hr,by simpa only [h1] using ha,by simpa only [h2] using hb⟩

theorem numericRows_subcell {r : NumericRow} (hr : r∈numericRows) :
    ∃ c∈cells,r.key=(c.lo,c.hi,c.iz,c.iy) := by
  have hh : r.key∈numericRows.map NumericRow.key := List.mem_map.mpr ⟨r,hr,rfl⟩
  rw [numericRows_keys] at hh
  obtain ⟨c,hc,he⟩:=List.mem_map.mp hh
  exact ⟨c,hc,he.symm⟩

end Second.Frames.CompactPrincipal

