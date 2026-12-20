import Second.Frames.MiddlePrefixLowData00
import Second.Frames.MiddlePrefixLowData01
import Second.Frames.MiddlePrefixLowData02
import Second.Frames.MiddlePrefixLowData03
import Second.Frames.MiddlePrefixLowData04
import Second.Frames.MiddlePrefixLowData05

namespace Second.Frames.MiddlePrefix
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem seed00_valid : seed00.valid := by
  change PrefixTicket.zero.valid
  exact PrefixTicket.zero_valid
theorem block00_valid : ∀ r∈block00,r.valid := PrefixTicket.checked_valid seed00_valid checked00

theorem seed01_valid : seed01.valid := by
  have h : seed01=(block00.getLastD seed00) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed00_valid checked00
theorem block01_valid : ∀ r∈block01,r.valid := PrefixTicket.checked_valid seed01_valid checked01

theorem seed02_valid : seed02.valid := by
  have h : seed02=(block01.getLastD seed01) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed01_valid checked01
theorem block02_valid : ∀ r∈block02,r.valid := PrefixTicket.checked_valid seed02_valid checked02

theorem seed03_valid : seed03.valid := by
  have h : seed03=(block02.getLastD seed02) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed02_valid checked02
theorem block03_valid : ∀ r∈block03,r.valid := PrefixTicket.checked_valid seed03_valid checked03

theorem seed04_valid : seed04.valid := by
  have h : seed04=(block03.getLastD seed03) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed03_valid checked03
theorem block04_valid : ∀ r∈block04,r.valid := PrefixTicket.checked_valid seed04_valid checked04

theorem seed05_valid : seed05.valid := by
  have h : seed05=(block04.getLastD seed04) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed04_valid checked04
theorem block05_valid : ∀ r∈block05,r.valid := PrefixTicket.checked_valid seed05_valid checked05

theorem seed06_valid : seed06.valid := by
  have h : seed06=(block05.getLastD seed05) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed05_valid checked05
theorem block06_valid : ∀ r∈block06,r.valid := PrefixTicket.checked_valid seed06_valid checked06

theorem seed07_valid : seed07.valid := by
  have h : seed07=(block06.getLastD seed06) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed06_valid checked06
theorem block07_valid : ∀ r∈block07,r.valid := PrefixTicket.checked_valid seed07_valid checked07

theorem seed08_valid : seed08.valid := by
  have h : seed08=(block07.getLastD seed07) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed07_valid checked07
theorem block08_valid : ∀ r∈block08,r.valid := PrefixTicket.checked_valid seed08_valid checked08

theorem seed09_valid : seed09.valid := by
  have h : seed09=(block08.getLastD seed08) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed08_valid checked08
theorem block09_valid : ∀ r∈block09,r.valid := PrefixTicket.checked_valid seed09_valid checked09

theorem seed10_valid : seed10.valid := by
  have h : seed10=(block09.getLastD seed09) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed09_valid checked09
theorem block10_valid : ∀ r∈block10,r.valid := PrefixTicket.checked_valid seed10_valid checked10

theorem seed11_valid : seed11.valid := by
  have h : seed11=(block10.getLastD seed10) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed10_valid checked10
theorem block11_valid : ∀ r∈block11,r.valid := PrefixTicket.checked_valid seed11_valid checked11

theorem seed12_valid : seed12.valid := by
  have h : seed12=(block11.getLastD seed11) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed11_valid checked11
theorem block12_valid : ∀ r∈block12,r.valid := PrefixTicket.checked_valid seed12_valid checked12

theorem seed13_valid : seed13.valid := by
  have h : seed13=(block12.getLastD seed12) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed12_valid checked12
theorem block13_valid : ∀ r∈block13,r.valid := PrefixTicket.checked_valid seed13_valid checked13

theorem seed14_valid : seed14.valid := by
  have h : seed14=(block13.getLastD seed13) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed13_valid checked13
theorem block14_valid : ∀ r∈block14,r.valid := PrefixTicket.checked_valid seed14_valid checked14

theorem seed15_valid : seed15.valid := by
  have h : seed15=(block14.getLastD seed14) := by decide +kernel
  rw [h]
  exact PrefixTicket.last_valid seed14_valid checked14
theorem block15_valid : ∀ r∈block15,r.valid := PrefixTicket.checked_valid seed15_valid checked15

def allLow : List PrefixTicket := seed00::(block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15)
theorem appendValid {xs ys : List PrefixTicket} (hx : ∀ r∈xs,r.valid) (hy : ∀ r∈ys,r.valid) : ∀ r∈xs++ys,r.valid := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem allLow_valid (r : PrefixTicket) (hr : r∈allLow) : r.valid := by
  unfold allLow at hr
  rcases List.mem_cons.mp hr with h|h
  · rw [h];exact seed00_valid
  · exact (appendValid block00_valid (appendValid block01_valid (appendValid block02_valid (appendValid block03_valid (appendValid block04_valid (appendValid block05_valid (appendValid block06_valid (appendValid block07_valid (appendValid block08_valid (appendValid block09_valid (appendValid block10_valid (appendValid block11_valid (appendValid block12_valid (appendValid block13_valid (appendValid block14_valid (block15_valid)))))))))))))))) r h
end Second.Frames.MiddlePrefix
