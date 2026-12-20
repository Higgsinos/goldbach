import SpectralChen.Transfer.GlobalResolventMicroQuad
import SpectralChen.Transfer.GlobalResolventLowerCheck

namespace SpectralChen.Resolvent.Finite.Micro
open Lanes

structure Table where
  H : ℕ
  r : ℕ
  ref : Bool
  mark : Bool
  fee : List Fee
  deriving Inhabited

def count (iz : ℕ) :=
  if iz < 40 then 0 else
  [4,4,5,5,5,5,6,6,7,7,7,8,8,8,9,10,10,10,11,11,12,13,14,14,15,15,17,17,18,20][iz-40]?.getD 0

def ordinary (hi iz : ℕ) (mark : Bool) : Table := ⟨hi*2/25,count iz,false,mark,[]⟩

def gate (I : List ℕ) :=
  ceilQuot (64* (if I.length = 8 then 19896383944 else proposedPrefix I.length)) (2^30)

def primeFee (mark : Bool) (I : List ℕ) : Fee :=
  let f := S*6*100001*2^I.length
  let t := 50000*gate I + if mark then (50000-207*193)*128 else 542*193*128
  ⟨ceilQuot (f*t) (100000*193000*128),0,ceilQuot (f*50000*32) (100000*193000),0,0,0⟩

namespace Table
variable (T : Table)

def n := T.H+1
def m := if T.mark then T.H-64 else T.H
def capInt := if T.ref then ceilQuot (1015*S) 1000 else ceilQuot (1001*S) 1000
def seed := (if T.ref then 20 else 2)*T.H*(S/32)
def shape : OpeningGroup := ⟨0,T.H,64,T.n,0,0,0,0,0,0⟩
def primes := Lower.segment T.r
def entry (I : List ℕ) := if T.ref then T.fee[I.length]?.getD default else primeFee T.mark I
def next (p : ℕ) (X : Pair) :=
  Lanes.step T.n T.capInt (OpeningGroup.rate p) (T.shape.shift p) X X
def offer (I : List ℕ) := (T.entry I).listing T.n T.m (fast 64 T.n) (slow 64 T.n)
def adjust (I : List ℕ) (X : Pair) :=
  if I.length ≤ 8 then Lanes.head T.n (gate I) (T.offer I) X else X
def replay : List ℕ → Pair
  | [] => T.adjust [] (Lanes.start T.n T.capInt T.seed)
  | p::I => T.adjust (p::I) (T.next p (replay I))
def initial := T.replay T.primes
def checkOffer (I : List ℕ) : Bool :=
  if I.length ≤ 8 then (T.entry I).ok && decide (I.prod*prec ≤ lower (gate I) 64) else true
def valid : List ℕ → Bool
  | [] => T.checkOffer []
  | p::I => valid I && (T.replay I).check T.n && T.shape.checkRate p && T.checkOffer (p::I)
def check := decide (T.H ≤ 2048 ∧ T.seed < lim) &&
  checkTables 64 T.n && T.valid T.primes && T.initial.check T.n && antiCheck T.n T.initial

theorem checked {T : Table} (h : T.check = true) :
    (T.H ≤ 2048 ∧ T.seed < lim) ∧ Tables 64 T.n (fast 64 T.n) (slow 64 T.n) ∧
    T.valid T.primes = true ∧ T.initial.bounded T.n ∧ antiCheck T.n T.initial = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,tables_spec h.1.1.1.2,h.1.1.2,Pair.check_spec h.1.2,h.2⟩

theorem bounded {T : Table} (h : T.check = true) : T.initial.bounded T.n := (checked h).2.2.2.1

theorem antitone {T : Table} (h : T.check = true) {c : ℝ} (hc : 0 ≤ c) :
    Antitone (view T.n c T.initial) := anti_spec hc (checked h).2.2.2.2

end Table
end SpectralChen.Resolvent.Finite.Micro
#print axioms SpectralChen.Resolvent.Finite.Micro.Table.checked
