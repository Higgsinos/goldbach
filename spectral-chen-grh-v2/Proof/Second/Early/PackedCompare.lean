import Second.Early.PackedSource
import Second.Early.PackedEnvelope
import Second.Early.Data03
import Second.Early.Data45

/-! Packed replay of the grouped early-cell comparisons. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower)

def directPacked03 (row : Row03) (up down : ℕ) (ticks : List Tick) (bins : Array (ℕ×ℕ)) : ℕ :=
  let k := row.lo*2/25
  let i := 4*row.Z
  let j := 4*row.Y
  let cut := min 416 (2*row.Y)
  let den := (ticks.map (fun t => t.prime-1)).prod
  let num := (ticks.map (fun t => t.prime-2)).prod
  let d := lane down k
  let U := ceilNat (priceScale*row.hi*den) (1600*num)
  let ordinary := (List.range (j-i)).foldl (fun x a =>
    let h := i+a+1
    x+(bins[h]?.getD (0,0)).1*(priceScale+lane up (k-h))) 0
  let ordinary := ordinary+(if 832<j then 2*err03 j*(priceScale+lane up (k-j)) else 0)
  let squares := (List.range (min j 832-i)).foldl (fun x a =>
    let h := i+a+1
    let v := if 2*h≤k then min U (priceScale+lane up (k-2*h)) else U
    x+(bins[h]?.getD (0,0)).2*v) 0
  10*d*priceScale+5*(ordinary+squares)+U*
    (360*ceilNat (priceScale*prec) (lower row.lo 800)+11*ceilNat (priceScale*prec) (lower cut 32))

def checkPackedRow03 (row : Row03) (up down : ℕ) (ticks : List Tick) (bins : Array (ℕ×ℕ)) : Bool :=
  let cost := directPacked03 row up down ticks bins
  let D := 10*priceScale*priceScale
  decide (10000*(row.reflection*D+cost*scaleReflection)+23*D*scaleReflection<10000*D*scaleReflection)

def checkPackedGroup03 (g : Group03) (allTicks : List Tick) (bins : Array (ℕ×ℕ)) : Bool :=
  let ts := allTicks.take g.count
  let cp := config03 g.H true
  let cn := config03 g.H false
  let p := cp.packedProfile ts
  let n := cn.packedProfile ts
  let up := p.2.envelope (cp.H+1) false
  let down := n.2.envelope (cn.H+1) true
  p.1 && n.1 && g.rows.all (fun r => checkPackedRow03 r up down ts bins)

def packedGridPrice (u k j : ℕ) : ℕ := priceScale+lane u (k-j)

def directPacked45 (r : Row45) (u d : ℕ) (ticks extra : Array ℕ)
    (primes : List (ℕ×ℕ)) : ℕ×ℕ×ℕ :=
  let k := r.lo/8
  let y := r.Y/4
  let stop := min 416 (k/2)
  let x := (List.range (y-224)).foldl (fun acc i =>
    let j := i+225
    acc+ticks[j]?.getD 0*packedGridPrice u k j) 0
  let x := x+extra[y]?.getD 0*packedGridPrice u k y
  let q := primes.filter (fun p => r.lastPrime<p.1)
  let small1 := q.foldl (fun acc p => acc+ceilNat priceScale (p.1-1)*packedGridPrice u k p.2) 0
  let small2 := q.foldl (fun acc p => acc+ceilNat priceScale (p.1*(p.1-1))*packedGridPrice u k (2*p.2)) 0
  let bins := (List.range (stop-224)).foldl (fun acc i =>
    let j := i+225
    acc+ceilNat (ticks[j]?.getD 0*prec) (lower (j-1) 32)*packedGridPrice u k (2*j)) 0
  (lane d k,x+small1,small2+bins)

def checkPackedRow45 (r : Row45) (u d : ℕ) (ticks extra : Array ℕ) (primes : List (ℕ×ℕ)) : Bool :=
  let (D,A,SQ) := directPacked45 r u d ticks extra primes
  let a := priceScale
  let den := 2*a*a
  let tailDen := 100*128*r.v
  let direct := 2*D*a+A+2*SQ
  decide (10000*(direct*tailDen*scale45+15*r.hi*r.tail*den*scale45+
    (40000000+r.reflection)*den*tailDen)+23*den*tailDen*scale45 < 10000*den*tailDen*scale45)

def checkPackedGroup45 (g : Group45) (allTicks : List Tick) (ticks extra : Array ℕ)
    (primes : List (ℕ×ℕ)) : Bool :=
  let ts := allTicks.take g.count
  let cp := config45 g.H true
  let cn := config45 g.H false
  let p := cp.packedProfile ts
  let n := cn.packedProfile ts
  let up := p.2.envelope (cp.H+1) false
  let down := n.2.envelope (cn.H+1) true
  p.1 && n.1 && g.rows.all (fun r => checkPackedRow45 r up down ticks extra primes)

end Second.Early
