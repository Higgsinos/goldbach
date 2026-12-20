import Second.Early.VeryShortNumeric

/-! For numerical checking the finite prime set is represented by its
original duplicate-free ordered list. The comparison has exactly the
same ordinary, square and terminal charges. -/
namespace Second.Early
open Finset Second.Flow
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

theorem primes02_nodup : primes02.Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [primes02_match]
  exact SpectralChen.Resolvent.Finite.Early.listed.1

def listOrdinary02 (row : Row02) : ℕ := (primes02.map fun p => oneFee02 row p.1 p.2).sum

def listSquare02 (row : Row02) : ℕ := (primes02.map fun p => squareFee02 row p.1 p.2*(if row.y<p.1 then 2 else 1)).sum

theorem listOrdinary02_eq (row : Row02) : listOrdinary02 row=ordinaryBook02 row := by
  unfold listOrdinary02 ordinaryBook02
  exact (List.sum_toFinset _ primes02_nodup).symm

theorem listSquare02_eq (row : Row02) : listSquare02 row=squareBook02 row := by
  unfold listSquare02 squareBook02
  exact (List.sum_toFinset _ primes02_nodup).symm

def checkListRow02 (row : Row02) : Bool :=
  let cost := lossFee02 row+restoreFee02 row+tailBook02 row+row.reflection+100
  decide (10000*(2*cost+listOrdinary02 row+listSquare02 row)+23*2*scale02<10000*2*scale02)

theorem checkListRow02_eq (row : Row02) : checkListRow02 row=checkActualRow02 row := by
  unfold checkListRow02 checkActualRow02
  rw [listOrdinary02_eq,listSquare02_eq]

end Second.Early

