import Second.Flow.ProfileData02

/-! The reflected charge for 122.25 ≤ log N < 122.5 is fixed. Starting
with the same ordinary state at tick 249, compare the certified channel
with the bound obtained by keeping the incoming conductor budget. -/

namespace Second.Flow.Compact.ResponseTest
open Second.Early Data02

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The switch changes only the factor multiplying the incoming
conductor budget. The mass, denominator and clock shift are fixed. -/
def factor (measured : Bool) (j M : ℕ) (last : Bool) : ℕ :=
  if measured then slotAttenuation j 32 (ceilNat (j*8) 32) 8 M last else S

theorem factor_bound (j M : ℕ) (last : Bool) :
    factor true j M last ≤ factor false j M last := by
  simp only [factor, ite_true, Bool.false_eq_true, ite_false]
  exact min_le_left _ _

def step (measured : Bool) (P : BlockGrid) (j M : ℕ) (last : Bool) : BlockGrid :=
  if M = 0 then P else
    (BlockGrid.checkedRun 529 (ceilNat (j*8) 32) (alphaPrice M)
      (factor measured j M last) cap P).2

theorem step_eq (P : BlockGrid) (j M : ℕ) (last : Bool) :
    step true P j M last = (packedSlot 529 32 8 P j M last).2 := by
  by_cases h : M = 0 <;> simp only [step,packedSlot,factor,h,ite_true,ite_false]

def walk (measured : Bool) (P : BlockGrid) (j : ℕ) : ℕ → BlockGrid
  | 0 => P
  | n+1 => walk measured (step measured P (j+1) (regularData 32 (j+1)).mass false) (j+1) n

lemma walk_scan (P : BlockGrid) (j n : ℕ) :
    walk true P j n = (scanSegment 529 32 8 P [] j n).2 := by
  induction n generalizing P j with
  | zero => rfl
  | succ n ih => rw [walk,step_eq,ih,scanSegment]

lemma walk_add (b : Bool) (P : BlockGrid) (j n t : ℕ) :
    walk b P j (n+t) = walk b (walk b P j n) (j+n) t := by
  induction n generalizing P j with
  | zero => simp [walk]
  | succ n ih =>
    simp only [Nat.succ_add, walk, ih, show j+1+n = j+(n+1) by omega]

lemma from_record {P Q : BlockGrid} {j n : ℕ}
    (h : scanSegment 529 32 8 P [] j n = (true,Q)) :
    walk true P j n = Q := by rw [walk_scan,h]

lemma join {b : Bool} {P Q R : BlockGrid} {j n t : ℕ}
    (h : walk b P j n = Q) (k : walk b Q (j+n) t = R) :
    walk b P j (n+t) = R := by rw [walk_add,h,k]

theorem common_state : walk true checkpoint000 153 96 = checkpoint006 := by
  exact join (t:=80) (from_record regular000)
    (join (t:=64) (from_record regular001)
      (join (t:=48) (from_record regular002)
        (join (t:=32) (from_record regular003)
          (join (t:=16) (from_record regular004) (from_record regular005)))))

def finish (b : Bool) (P : BlockGrid) : BlockGrid :=
  BlockGrid.lowerEnvelope 529 (step b P 364 (terminalData 32 364).mass true)

def response (b : Bool) : BlockGrid :=
  finish b (walk b (walk true checkpoint000 153 96) 249 115)

theorem measured_response : response true = env014 := by
  have h : walk true checkpoint006 249 115 = checkpoint014 :=
    join (t:=99) (from_record regular006)
      (join (t:=83) (from_record regular007)
        (join (t:=67) (from_record regular008)
          (join (t:=51) (from_record regular009)
            (join (t:=35) (from_record regular010)
              (join (t:=19) (from_record regular011)
                (join (t:=3) (from_record regular012) (from_record regular013)))))))
  rw [response,common_state,h,finish,step_eq,slot014]
  exact envEq014

/-- Use the same upward allowances as the mother row. -/
def charge (P : BlockGrid) : ℕ :=
  let neg := packedPriceAt P 32 8 true 1952 + 100
  let tag := packedTagNum P 32 8 1952 364 1320 + 10^19
  320*S^2 + 2*S*10^13*neg + (10^13+2)*tag + (660201+205613321)*2*S^2*10000

def limit : ℕ := 9977*2*S^2*10^9
def millionth : ℕ := 2*S^2*10^7

theorem measured_margin : charge (response true) + 418*millionth < limit := by
  rw [measured_response]
  decide +kernel

end Second.Flow.Compact.ResponseTest
