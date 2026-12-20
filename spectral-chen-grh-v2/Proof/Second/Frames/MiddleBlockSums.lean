import Second.Frames.MiddleFourModes

/-! The four exact integer triples form an additive measure on lists of
quotient blocks.  Splitting the table does not split an arithmetic bound:
no norms or comparisons enter the concatenation identity. -/

namespace Second.Frames.ExactMiddleRow

def join3 (a b : Moment3) : Moment3 :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)

def join4 (a b : FourModes) : FourModes :=
  (join3 a.1 b.1, join3 a.2.1 b.2.1, join3 a.2.2.1 b.2.2.1, join3 a.2.2.2 b.2.2.2)

theorem measure3_append (bs cs : List QuotientBlock) (h o : Bool) :
    measure3 (bs ++ cs) h o = join3 (measure3 bs h o) (measure3 cs h o) := by
  simp only [measure3, join3, quotientPrice, List.map_append, List.sum_append]

theorem four_append {f : ℕ → PrefixTicket} {bs cs : List QuotientIndices} {x y : FourModes}
    (hx : fourMeasures (blocksAt f bs) = x) (hy : fourMeasures (blocksAt f cs) = y) :
    fourMeasures (blocksAt f (bs ++ cs)) = join4 x y := by
  rw [← hx, ← hy]
  simp only [blocksAt, List.map_append, fourMeasures, measure3_append, join4]

end Second.Frames.ExactMiddleRow
