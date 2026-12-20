import Second.Early.Reciprocal
import Second.Early.GeometryTable

/-! Every used reciprocal-bin coefficient is checked against the
independent fine or spectral arithmetic bound. -/
namespace Second.Early
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def coreList0 : List ℕ := List.range' 161 16
theorem coreCheck0 : coreList0.all checkCore03=true := by decide +kernel
def coreList1 : List ℕ := List.range' 177 16
theorem coreCheck1 : coreList1.all checkCore03=true := by decide +kernel
def coreList2 : List ℕ := List.range' 193 16
theorem coreCheck2 : coreList2.all checkCore03=true := by decide +kernel
def coreList3 : List ℕ := List.range' 209 16
theorem coreCheck3 : coreList3.all checkCore03=true := by decide +kernel
def coreList4 : List ℕ := List.range' 225 16
theorem coreCheck4 : coreList4.all checkCore03=true := by decide +kernel
def coreList5 : List ℕ := List.range' 241 16
theorem coreCheck5 : coreList5.all checkCore03=true := by decide +kernel
def coreList6 : List ℕ := List.range' 257 16
theorem coreCheck6 : coreList6.all checkCore03=true := by decide +kernel
def coreList7 : List ℕ := List.range' 273 16
theorem coreCheck7 : coreList7.all checkCore03=true := by decide +kernel
def coreList8 : List ℕ := List.range' 289 16
theorem coreCheck8 : coreList8.all checkCore03=true := by decide +kernel
def coreList9 : List ℕ := List.range' 305 16
theorem coreCheck9 : coreList9.all checkCore03=true := by decide +kernel
def coreList10 : List ℕ := List.range' 321 16
theorem coreCheck10 : coreList10.all checkCore03=true := by decide +kernel
def coreList11 : List ℕ := List.range' 337 16
theorem coreCheck11 : coreList11.all checkCore03=true := by decide +kernel
def coreList12 : List ℕ := List.range' 353 16
theorem coreCheck12 : coreList12.all checkCore03=true := by decide +kernel
def coreList13 : List ℕ := List.range' 369 16
theorem coreCheck13 : coreList13.all checkCore03=true := by decide +kernel
def coreList14 : List ℕ := List.range' 385 16
theorem coreCheck14 : coreList14.all checkCore03=true := by decide +kernel
def coreList15 : List ℕ := List.range' 401 16
theorem coreCheck15 : coreList15.all checkCore03=true := by decide +kernel
def coreList16 : List ℕ := List.range' 417 16
theorem coreCheck16 : coreList16.all checkCore03=true := by decide +kernel
def coreList17 : List ℕ := List.range' 433 16
theorem coreCheck17 : coreList17.all checkCore03=true := by decide +kernel
def coreList18 : List ℕ := List.range' 449 16
theorem coreCheck18 : coreList18.all checkCore03=true := by decide +kernel
def coreList19 : List ℕ := List.range' 465 16
theorem coreCheck19 : coreList19.all checkCore03=true := by decide +kernel
def coreList20 : List ℕ := List.range' 481 16
theorem coreCheck20 : coreList20.all checkCore03=true := by decide +kernel
def coreList21 : List ℕ := List.range' 497 16
theorem coreCheck21 : coreList21.all checkCore03=true := by decide +kernel
def coreList22 : List ℕ := List.range' 513 16
theorem coreCheck22 : coreList22.all checkCore03=true := by decide +kernel
def coreList23 : List ℕ := List.range' 529 16
theorem coreCheck23 : coreList23.all checkCore03=true := by decide +kernel
def coreList24 : List ℕ := List.range' 545 16
theorem coreCheck24 : coreList24.all checkCore03=true := by decide +kernel
def coreList25 : List ℕ := List.range' 561 16
theorem coreCheck25 : coreList25.all checkCore03=true := by decide +kernel
def coreList26 : List ℕ := List.range' 577 16
theorem coreCheck26 : coreList26.all checkCore03=true := by decide +kernel
def coreList27 : List ℕ := List.range' 593 16
theorem coreCheck27 : coreList27.all checkCore03=true := by decide +kernel
def coreList28 : List ℕ := List.range' 609 16
theorem coreCheck28 : coreList28.all checkCore03=true := by decide +kernel
def coreList29 : List ℕ := List.range' 625 16
theorem coreCheck29 : coreList29.all checkCore03=true := by decide +kernel
def coreList30 : List ℕ := List.range' 641 16
theorem coreCheck30 : coreList30.all checkCore03=true := by decide +kernel
def coreList31 : List ℕ := List.range' 657 16
theorem coreCheck31 : coreList31.all checkCore03=true := by decide +kernel
def coreList32 : List ℕ := List.range' 673 16
theorem coreCheck32 : coreList32.all checkCore03=true := by decide +kernel
def coreList33 : List ℕ := List.range' 689 16
theorem coreCheck33 : coreList33.all checkCore03=true := by decide +kernel
def coreList34 : List ℕ := List.range' 705 16
theorem coreCheck34 : coreList34.all checkCore03=true := by decide +kernel
def coreList35 : List ℕ := List.range' 721 16
theorem coreCheck35 : coreList35.all checkCore03=true := by decide +kernel
def coreList36 : List ℕ := List.range' 737 16
theorem coreCheck36 : coreList36.all checkCore03=true := by decide +kernel
def coreList37 : List ℕ := List.range' 753 16
theorem coreCheck37 : coreList37.all checkCore03=true := by decide +kernel
def coreList38 : List ℕ := List.range' 769 16
theorem coreCheck38 : coreList38.all checkCore03=true := by decide +kernel
def coreList39 : List ℕ := List.range' 785 16
theorem coreCheck39 : coreList39.all checkCore03=true := by decide +kernel
def coreList40 : List ℕ := List.range' 801 16
theorem coreCheck40 : coreList40.all checkCore03=true := by decide +kernel
def coreList41 : List ℕ := List.range' 817 16
theorem coreCheck41 : coreList41.all checkCore03=true := by decide +kernel
theorem micro_core_data : (List.range' 161 672).all checkCore03=true := by
  have h : List.range' 161 672 = coreList0 ++ coreList1 ++ coreList2 ++ coreList3 ++ coreList4 ++ coreList5 ++ coreList6 ++ coreList7 ++ coreList8 ++ coreList9 ++ coreList10 ++ coreList11 ++ coreList12 ++ coreList13 ++ coreList14 ++ coreList15 ++ coreList16 ++ coreList17 ++ coreList18 ++ coreList19 ++ coreList20 ++ coreList21 ++ coreList22 ++ coreList23 ++ coreList24 ++ coreList25 ++ coreList26 ++ coreList27 ++ coreList28 ++ coreList29 ++ coreList30 ++ coreList31 ++ coreList32 ++ coreList33 ++ coreList34 ++ coreList35 ++ coreList36 ++ coreList37 ++ coreList38 ++ coreList39 ++ coreList40 ++ coreList41 := by decide +kernel
  rw [h]
  simp only [List.all_append,coreCheck0,coreCheck1,coreCheck2,coreCheck3,coreCheck4,coreCheck5,coreCheck6,coreCheck7,coreCheck8,coreCheck9,coreCheck10,coreCheck11,coreCheck12,coreCheck13,coreCheck14,coreCheck15,coreCheck16,coreCheck17,coreCheck18,coreCheck19,coreCheck20,coreCheck21,coreCheck22,coreCheck23,coreCheck24,coreCheck25,coreCheck26,coreCheck27,coreCheck28,coreCheck29,coreCheck30,coreCheck31,coreCheck32,coreCheck33,coreCheck34,coreCheck35,coreCheck36,coreCheck37,coreCheck38,coreCheck39,coreCheck40,coreCheck41,Bool.true_and]

def tailList0 : List ℕ := List.range' 833 16
theorem tailCheck0 : tailList0.all checkTail03=true := by decide +kernel
def tailList1 : List ℕ := List.range' 849 16
theorem tailCheck1 : tailList1.all checkTail03=true := by decide +kernel
def tailList2 : List ℕ := List.range' 865 16
theorem tailCheck2 : tailList2.all checkTail03=true := by decide +kernel
def tailList3 : List ℕ := List.range' 881 16
theorem tailCheck3 : tailList3.all checkTail03=true := by decide +kernel
def tailList4 : List ℕ := List.range' 897 16
theorem tailCheck4 : tailList4.all checkTail03=true := by decide +kernel
def tailList5 : List ℕ := List.range' 913 16
theorem tailCheck5 : tailList5.all checkTail03=true := by decide +kernel
def tailList6 : List ℕ := List.range' 929 16
theorem tailCheck6 : tailList6.all checkTail03=true := by decide +kernel
def tailList7 : List ℕ := List.range' 945 8
theorem tailCheck7 : tailList7.all checkTail03=true := by decide +kernel
theorem micro_tail_data : (List.range' 833 120).all checkTail03=true := by
  have h : List.range' 833 120 = tailList0 ++ tailList1 ++ tailList2 ++ tailList3 ++ tailList4 ++ tailList5 ++ tailList6 ++ tailList7 := by decide +kernel
  rw [h]
  simp only [List.all_append,tailCheck0,tailCheck1,tailCheck2,tailCheck3,tailCheck4,tailCheck5,tailCheck6,tailCheck7,Bool.true_and]

theorem micro_core_checked {g : Group03} {row : Row03} (hg : g ∈ groups03) (hr : row ∈ g.rows)
    {l : ℕ} (hl : l ∈ Ioc (4*row.Z) (min (4*row.Y) 832)) : checkCore03 l=true := by
  have hZ := (geometry03 hg hr).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hl
  exact (List.all_eq_true.mp micro_core_data) l (by rw [List.mem_range'_1]; omega)

theorem micro_tail_checked {g : Group03} {row : Row03} (hg : g ∈ groups03) (hr : row ∈ g.rows)
    {l : ℕ} (hl : l ∈ Ioc 832 (4*row.Y)) : checkTail03 l=true := by
  have h : groups03.all (fun g => g.rows.all fun row => decide (4*row.Y≤952))=true := by decide +kernel
  have hY := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr)
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hl
  exact (List.all_eq_true.mp micro_tail_data) l (by rw [List.mem_range'_1]; omega)

end Second.Early
