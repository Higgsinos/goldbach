import Second.Early.Compare03

/-! Integer comparison for the 42.28--56 cells at the thirty-second
logarithmic grid. Spectral root prices are the same singleton clock. -/
namespace Second.Early
open Second.Flow
open SpectralChen.Resolvent.Finite (prec lower)
open SpectralChen.Lanes (fast)

structure Row45 where
  lo : ℕ
  hi : ℕ
  Z : ℕ
  Y : ℕ
  v : ℕ
  tail : ℕ
  lastPrime : ℕ
  reflection : ℕ
  deriving Repr

structure Group45 where
  H : ℕ
  count : ℕ
  rows : List Row45
  deriving Repr

def config45 (H : ℕ) (mark : Bool) : Config :=
  ⟨H*16,32,mark,if mark then 61 else 601,if mark then 128 else 0,7,fast 32 (H*16+1)⟩

def gridPrice (u : Array ℕ) (k j : ℕ) : ℕ := priceScale+u[k-j]?.getD 0

def directCharge45 (r : Row45) (u d : Array ℕ) (ticks extra : Array ℕ)
    (primes : List (ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  let k := r.lo/8
  let y := r.Y/4
  let stop := min 416 (k/2)
  let x := (List.range (y-224)).foldl (fun acc i =>
    let j := i+225
    acc+ticks[j]?.getD 0*gridPrice u k j) 0
  let x := x+extra[y]?.getD 0*gridPrice u k y
  let q := primes.filter (fun p => r.lastPrime < p.1)
  let small1 := q.foldl (fun acc p => acc+ceilNat priceScale (p.1-1)*gridPrice u k p.2) 0
  let small2 := q.foldl (fun acc p => acc+ceilNat priceScale (p.1*(p.1-1))*gridPrice u k (2*p.2)) 0
  let bins := (List.range (stop-224)).foldl (fun acc i =>
    let j := i+225
    acc+ceilNat (ticks[j]?.getD 0*prec) (lower (j-1) 32)*gridPrice u k (2*j)) 0
  (d[k]?.getD 0,x+small1,small2+bins)

def scale45 : ℕ := 10^12

def checkRow45 (r : Row45) (u d : Array ℕ) (ticks extra : Array ℕ) (primes : List (ℕ×ℕ)) : Bool :=
  let (D,A,SQ) := directCharge45 r u d ticks extra primes
  let a := priceScale
  let den := 2*a*a
  -- Multiplying the full final inequality by the common denominator
  -- keeps each positive contribution in its original normalization.
  let tailDen := 100*128*r.v
  let direct := 2*D*a+A+2*SQ
  decide (10000*(direct*tailDen*scale45 + 15*r.hi*r.tail*den*scale45 +
    (40000000+r.reflection)*den*tailDen)+23*den*tailDen*scale45 <
    10000*den*tailDen*scale45)

def checkGroup45 (g : Group45) (allTicks : List Tick) (ticks extra : Array ℕ) (primes : List (ℕ×ℕ)) : Bool :=
  let p := allTicks.take g.count
  let u := ((config45 g.H true).profile p).envelope false
  let d := ((config45 g.H false).profile p).envelope true
  g.rows.all (fun r => checkRow45 r u d ticks extra primes)

end Second.Early
