import Chen.Intervals.S678.S678Data

/-! Directed comparisons at each actual row. The upper and lower
coordinates use exactly the same prime stream. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open S09 (Row)

def degree : ℕ := 3
def acceptAt (h : Bool) (z : OpeningGroup) (ref : Bool) (a : ℕ) :=
  if h then Middle.accept z ref degree a else Earlier.accept z ref degree a
def endAt (h : Bool) (z : OpeningGroup) (ref : Bool) (a : ℕ) :=
  if h then Middle.terminal z ref degree a else Earlier.terminal z ref degree a
def root (h : Bool) (z : OpeningGroup) (r : Row) := endAt h z false (r.lower z)
def atTriple (h : Bool) (z : OpeningGroup) (r : Row) (t : Quote) :=
  fetch (endAt h z true t.j).u (r.k z)
def negative (z : OpeningGroup) (r : Row) (x : Pair) := fetch x.d (r.k z)
def marked (z : OpeningGroup) (r : Row) (x : Pair) :=
  charge z.K x.u (r.k z) (r.lower z) (r.upper z)
def plus (z : OpeningGroup) (r : Row) (x : Pair) (j : ℕ) :=
  fetch x.u (r.k z-j)

def budget (h : Bool) (t : Quote) (b D X A U W : ℕ) :=
  decide (5*t.r*(S+A) ≤ 2*S*C ∧
    1000*((2*D*S+X)*(50*128*t.v*C) +
    128*t.v*S*((if h then 18 else 23)*(S+U)*t.e + 16*(S+W)*t.g + 100*t.r*(S+A)) +
    15*b*t.f*S^2*C) ≤ 999*(100*128*t.v*C*S^2))

def checkAt (h : Bool) (z : OpeningGroup) (r : Row) :=
  let x := root h z r
  let t := ticket r
  acceptAt h z false (r.lower z) && acceptAt h z true t.j &&
    pays (extra z.K (r.lower z)) && pays (extra z.K t.j) &&
    antiCheck z.n x && budget h t r.hi (negative z r x) (marked z r x) (atTriple h z r t)
    (plus z r x (if h then r.upper z else r.upper z-160)) (plus z r x (r.upper z+96))

def validAt (h : Bool) (i : ℕ) :=
  region.all fun r => !(high r == h && idx r == i) || checkAt h (group h i) r

end SignedReflection.Reciprocal.Lower
