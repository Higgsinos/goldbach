import Second.Early.Profile

/-! The three-coordinate short-cell clock. The exact initial external
totient ratio is included in every complete supported source. -/
namespace Second.Early

open Second.Flow
open SpectralChen.Resolvent.Finite (prec lower)

structure Row02 where
  left : ℕ
  root : ℕ
  endRoot : ℕ
  y : ℕ
  baseCount : ℕ
  reflection : ℕ
  deriving Repr

def odds02 : Array ℕ := #[3,5,7]
def prefixes02 : Array ℕ := #[1,3,15,105]
def logUnit02 : ℕ := 10^12
def scale02 : ℕ := 10^10

def source02 (r q phi qlog d dlog n prefixLog : ℕ) : AffineNat :=
  let top := 50000*(2*(qlog+dlog)+prefixLog)
  let f := if q=1 then top+193*558*logUnit02*2 else top-193*205*logUnit02*2
  ⟨0,ceilNat (priceScale*100001*6*phi*d*2^n*f) (100000*r*193000*logUnit02*2)⟩

def short02Piece (logs : Array ℕ) (r q phi qlog : ℕ) :
    ℕ → ℕ → ℕ → Bool → AffineNat
  | 0,d,dlog,b =>
    let m := if b then Config.cap else ⟨10^10*priceScale,0⟩
    if d*q ≤ r then m.choose (source02 r q phi qlog d dlog 0 0) else m
  | n+1,d,dlog,b =>
    let p := odds02[n]?.getD 0
    let pl := logs[n]?.getD 0
    let pref := prefixes02[n+1]?.getD 0
    let pfLog := (List.range (n+1)).foldl (fun a i => a+logs[i]?.getD 0) 0
    let m := if b then Config.cap else ⟨10^10*priceScale,0⟩
    let m := if d*q*pref ≤ r then m.choose (source02 r q phi qlog d dlog (n+1) pfLog) else m
    if d*q*p ≤ r ∨ b = false then
      let x := short02Piece logs r q phi qlog n d dlog b
      let y := if d*q*p ≤ r then short02Piece logs r q phi qlog n (d*p) (dlog+pl) (!b)
        else Config.cap
      let a := ceilNat (priceScale*flowDen) (flowNum*(p-2))
      let beta := ceilNat (priceScale*(flowDen+flowNum*(p-2))) (flowDen*p)
      m.choose (x.move y a beta)
    else m

def short02Price (logs : Array ℕ) (r q phi qlog : ℕ) (reverse : Bool) : ℕ :=
  (short02Piece logs r q phi qlog 3 1 0 reverse).total

def directCost02 (logs : Array ℕ) (row : Row02) (primes : List (ℕ×ℕ)) : ℕ × ℕ :=
  let b := row.left+1
  let B := scale02
  let total := primes.foldl (fun acc p =>
    let (q,ql) := p
    let one := if q ≤ row.y then ceilNat (B*(priceScale+short02Price logs row.root q (q-1) ql false))
      (priceScale*(q-1)) else 0
    let sq := ceilNat (B*b) (20*q*(q-1))
    let sq := if q*q ≤ row.root then min sq
      (ceilNat (B*(priceScale+short02Price logs row.root (q*q) (q*(q-1)) (2*ql) false))
        (priceScale*q*(q-1))) else sq
    acc+one+sq*(if q>row.y then 2 else 1)) 0
  let loss := ceilNat (B*short02Price logs row.root 1 1 0 true) priceScale
  let cost := loss+ceilNat (3*(3*row.baseCount+55)*b*B) (10*row.root*row.root)+row.reflection+
    (if row.endRoot>1500 then ceilNat (B*b) 30000 else 0)
  (cost,total)

def checkRow02 (logs : Array ℕ) (row : Row02) (primes : List (ℕ×ℕ)) : Bool :=
  let (cost,total) := directCost02 logs row primes
  decide (10000*(2*cost+total)+23*2*scale02 < 10000*2*scale02)

end Second.Early

