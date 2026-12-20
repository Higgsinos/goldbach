import Chen.Estimates.Upper.ReciprocalS09
import SpectralChen.Reflection.GlobalOrderedGridTail

noncomputable section
namespace SignedReflection.Reciprocal.Window
open Real Targets SpectralChen.Intervals.Rows.Ordered

theorem s09_main (d : Cell) (g : GRH) {A : ℝ} (hh : d.h = 1/64) (ha : A = d.Y-d.h)
    (hA : 35.8 ≤ A) (hb : 106 ≤ d.b) (hz₀ : 9.875 ≤ d.Z) (hz : d.Z ≤ w₀ d)
    (hu : d.b-d.Z-2*A ≤ A) {N : ℕ} (hn : 0 < N) (hl : log N ≤ d.b) :
    d.L N (fun _ => 1) ≤ N/6 * s09cost d A :=
  s09_grid d g hh ha hA hb hz hu hn hl
    (short_cumulative d (by linarith) fun _ ht s hs => Grid.T15 g hz₀ ht.1 s hs)

end SignedReflection.Reciprocal.Window
