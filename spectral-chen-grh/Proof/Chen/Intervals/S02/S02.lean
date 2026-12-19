import Chen.Finite.BinaryQuant
import SpectralChen.Reflection.GlobalOrderedEarlyJoin
import Chen.Count.IntervalAssembly

/-!
# Lower end of the quadratic prime window

At log N = 14 the analytic count takes over from the binary certificate.
Both are bounds for the same unrestricted count of first primes.
-/
namespace SignedReflection
open Targets Packets.Quantitative Real

theorem below21 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (hu : log N < 21) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 14 with h|h
  · exact FiniteBits.finite_count hn he h
  exact SpectralChen.Resolvent.Finite.Early.quantitative G he h hu.le

theorem s02 : RangeBound 14 21 := fun G N hn he _ hi => below21 G N hn he hi
#print axioms below21
#print axioms s02
end SignedReflection
