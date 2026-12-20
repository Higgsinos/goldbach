import Second.Early.Profile

/-! Exact integer comparisons on the early sixty-fourth-logarithm grid.
The two ordinary columns are replayed once per grouped cell horizon. -/
namespace Second.Early

open Second.Flow
open SpectralChen.Resolvent.Finite (prec lower)
open SpectralChen.Lanes (fast)

structure Row03 where
  lo : ℕ
  hi : ℕ
  Z : ℕ
  Y : ℕ
  reflection : ℕ
  deriving Repr

structure Group03 where
  H : ℕ
  count : ℕ
  rows : List Row03
  deriving Repr

def config03 (H : ℕ) (mark : Bool) : Config :=
  ⟨H,64,mark,if mark then 207 else 542,if mark then 128 else 0,8,fast 64 (H+1)⟩

def Grid.envelope {H : ℕ} (g : Grid H) (b : Bool) : Array ℕ :=
  ((List.range (H+1)).foldl (fun acc i =>
    let v := (g.read b i).total
    let w := if i = 0 then v else min v acc.1
    (w,acc.2.push w)) (0,#[])).2

def err03 (j : ℕ) : ℕ := ceilNat (priceScale*832^5) (1000*j^5)

def scaleReflection : ℕ := 10^10

def directCost03 (row : Row03) (up down : Array ℕ) (ticks : List Tick) (bins : Array (ℕ×ℕ)) : ℕ :=
  let k := row.lo*2/25
  let i := 4*row.Z
  let j := 4*row.Y
  let cut := min 416 (2*row.Y)
  let den := (ticks.map (fun t => t.prime-1)).prod
  let num := (ticks.map (fun t => t.prime-2)).prod
  let d := down[k]?.getD 0
  let U := ceilNat (priceScale*row.hi*den) (1600*num)
  let ordinary := (List.range (j-i)).foldl (fun x a =>
    let h := i+a+1
    x+(bins[h]?.getD (0,0)).1*(priceScale+up[k-h]?.getD 0)) 0
  let ordinary := ordinary+(if 832 < j then 2*err03 j*(priceScale+up[k-j]?.getD 0) else 0)
  let squares := (List.range (min j 832-i)).foldl (fun x a =>
    let h := i+a+1
    let v := if 2*h ≤ k then min U (priceScale+up[k-2*h]?.getD 0) else U
    x+(bins[h]?.getD (0,0)).2*v) 0
  10*d*priceScale+5*(ordinary+squares)+U*
    (360*ceilNat (priceScale*prec) (lower row.lo 800)+11*ceilNat (priceScale*prec) (lower cut 32))

def checkRow03 (row : Row03) (up down : Array ℕ) (ticks : List Tick) (bins : Array (ℕ×ℕ)) : Bool :=
  let cost := directCost03 row up down ticks bins
  let D := 10*priceScale*priceScale
  decide (10000*(row.reflection*D + cost*scaleReflection) + 23*D*scaleReflection <
    10000*D*scaleReflection)

def checkGroup03 (g : Group03) (allTicks : List Tick) (bins : Array (ℕ×ℕ)) : Bool :=
  let ticks := allTicks.take g.count
  let up := ((config03 g.H true).profile ticks).envelope false
  let down := ((config03 g.H false).profile ticks).envelope true
  g.rows.all (fun r => checkRow03 r up down ticks bins)

end Second.Early
