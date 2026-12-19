import SpectralChen.Clocks.GlobalLaneCharge
import Chen.Estimates.Upper.ReciprocalFastRows

/-! All tests for a long-range row. The two profiles are evaluated once
per group and indexed at the actual endpoint of each row. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)

def depth (z : OpeningGroup) : ℕ :=
  if z.K = 32 then 4 else if z.K = 16 then 5 else 6
def lastPrime (z : OpeningGroup) := z.H*z.K/10
def lastProduct (z : OpeningGroup) := z.H*z.K*19/100
def applies (z : OpeningGroup) (r : Row) := decide (128*z.lo ≤ r.lo ∧ r.lo < 128*z.H)

namespace Row
variable (r : Row) (z : OpeningGroup)
def k := r.lo*z.K/256
def lower := r.iz*z.K/128
def upper := r.iy*z.K/128
def refl := r.lo*z.K*19/12800
def one := terminal z false (depth z) (r.lower z)
def three := terminal z true (depth z) (r.refl z)
def minus := fetch (r.one z).d (r.k z)
def plus := fetch (r.one z).u (r.k z-r.upper z)
def debit := charge z.K (r.one z).u (r.k z) (r.lower z) (r.upper z)
def tr := fetch (r.three z).u (r.k z)

def indices := decide (r.lower z ≤ lastPrime z ∧ r.refl z ≤ lastProduct z ∧
  r.lower z < r.upper z ∧ r.upper z ≤ r.k z ∧ r.k z < z.n ∧
  19*z.K ≤ r.refl z ∧ 0 < r.refl z ∧ r.hi ≤ r.iz+3*r.iy)

def check := r.indices z && pays (extra z.K (r.lower z)) &&
  pays (extra z.K (r.refl z)) && antiCheck z.n (r.one z) &&
  decide (r.plus z ≤ 3*S) &&
  fitsBudget (r.minus z) (r.debit z) (r.tr z) r.m r.iz z.K (r.refl z)

end Row

def verify (z : OpeningGroup) :=
  decide (z.K ∣ 32) && accept z false (depth z) (lastPrime z) &&
  accept z true (depth z) (lastProduct z) &&
  rows.all (fun r => !applies z r || r.check z)

def Verify (i : ℕ) := verify (s09Group i)

end SignedReflection.Reciprocal.S09
