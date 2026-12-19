import SpectralChen.Samples.GlobalFineSum
import SpectralChen.Transfer.GlobalResolventMicroReading
import Chen.Estimates.Early.ReciprocalMicroRows

/-! A single comparison for both reflection ranges. All cost coordinates
are exact integers. The two actual mark sums share the same vector X. -/
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower vNum vDen)
open SpectralChen.Resolvent.Finite.Micro (ordinary Table)
open SpectralChen.Intervals.Rows.Ordered.Grid (up)
variable (r : Row)

def k := r.lo*2/25
def i := 4*r.iz
def j := 4*r.iy
def cut := min 416 (2*r.iy)
def plain := ordinary r.hi r.iz false
def tagged := ordinary r.hi r.iz true
def X := r.tagged.initial.u
def D := fetch r.plain.initial.d r.k
def R := SpectralChen.Intervals.Rows.Ordered.Grid.up (S*r.hi*vDen r.plain.primes) (1600*vNum r.plain.primes)
def smallExp (x d : ℕ) := SpectralChen.Intervals.Rows.Ordered.Grid.up (S*prec) (lower x d)
def root := smallExp r.lo 800
def tail := smallExp r.cut 32
def full := Fine.first r.X r.k r.i r.j
def twice := Fine.second r.X r.k r.R r.i r.j
def cost := 10*r.D*S + 5*(r.full+r.twice) + r.R*(360*r.root+11*r.tail)

def shape : Bool := decide (
    8400 ≤ r.lo ∧ r.hi ≤ 17200 ∧ 40 ≤ r.iz ∧ r.iz ≤ 69 ∧
    25 ∣ r.hi ∧ 50*(r.iy+r.iz) ≤ r.lo ∧
    r.hi ≤ 25*(r.iz+3*r.iy) ∧ r.j ≤ r.k ∧ 200 ≤ r.cut ∧ r.i ≤ 2*r.cut ∧
    r.k < r.plain.n ∧ r.k < r.tagged.n ∧
    0 < lower r.lo 800 ∧ 0 < lower r.cut 32)

def balance :=
  decide (1000*(r.cost*10000000000 + 10*r.m*S^2) ≤ 999*10*10000000000*S^2)
def paid : Bool := r.shape && r.plain.check && r.tagged.check && r.balance

end SignedReflection.Reciprocal.Micro.Row
