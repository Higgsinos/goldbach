import Chen.Tail.HalfLine
import Chen.Finite.BinaryQuant

/-!
# Coverage of the Mellin windows

The adjacent intervals are left closed and right open. The binary
certificate supplies the lower end. The unbounded estimate starts
at the right endpoint of the last compact interval.
-/
namespace SignedReflection.Targets
open SignedReflection.Packets

def RangeBound (a b : ℝ) : Prop := GRH → ∀ N : ℕ, 4 ≤ N → Even N →
  a ≤ Real.log N → Real.log N < b →
  (N:ℝ)/(1000 * (Real.log N)^2) < Quantitative.Rstar N

theorem quantitative_of_intervals (s2 : RangeBound 14 21) (s3 : RangeBound 21 42.28)
    (s4 : RangeBound 42.28 50) (s5 : RangeBound 50 56) (s6 : RangeBound 56 62)
    (s7 : RangeBound 62 67) (s8 : RangeBound 67 106) (s9 : RangeBound 106 4600)
    (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N : ℝ) / (1000 * (Real.log N)^2) < Quantitative.Rstar N := by
  rcases lt_or_ge (Real.log N) 14 with h | hlo
  · exact FiniteBits.finite_count hn he h
  rcases lt_or_ge (Real.log N) 21 with h | h
  · exact s2 G N hn he hlo h
  rcases lt_or_ge (Real.log N) 42.28 with h' | h'
  · exact s3 G N hn he h h'
  rcases lt_or_ge (Real.log N) 50 with h | h
  · exact s4 G N hn he h' h
  rcases lt_or_ge (Real.log N) 56 with h' | h'
  · exact s5 G N hn he h h'
  rcases lt_or_ge (Real.log N) 62 with h | h
  · exact s6 G N hn he h' h
  rcases lt_or_ge (Real.log N) 67 with h' | h'
  · exact s7 G N hn he h h'
  rcases lt_or_ge (Real.log N) 106 with h | h
  · exact s8 G N hn he h' h
  rcases lt_or_ge (Real.log N) 4600 with h' | h'
  · exact s9 G N hn he h h'
  exact HalfLine.common_bound G N he h'

#print axioms quantitative_of_intervals
end SignedReflection.Targets
