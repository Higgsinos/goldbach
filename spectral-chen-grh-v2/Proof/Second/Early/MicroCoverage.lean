import Second.Early.MicroNumeric
import Second.Early.MicroDataChecks

/-! A grouped fine-grid certificate supplies the two physical envelope
prices and every finite reciprocal charge. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes Real
open SignedReflection.Targets

def Group03.checked (g : Group03) : Bool :=
  let ts := ticks03.take g.count
  let cp := config03Literal g.H true
  let cn := config03Literal g.H false
  let p := cp.packedProfile ts
  let n := cn.packedProfile ts
  p.1 && n.1 && g.rows.all (fun row => checkActualRow03 row
    (p.2.envelope (cp.H+1) false) (n.2.envelope (cn.H+1) true) ts)

theorem Group03.checked_of_snapshots (g : Group03) (up down : PackedGrid) (U D : ℕ)
    (hP : (config03Literal g.H true).packedProfile (ticks03.take g.count)=(true,up))
    (hN : (config03Literal g.H false).packedProfile (ticks03.take g.count)=(true,down))
    (hU : up.envelope ((config03Literal g.H true).H+1) false=U)
    (hD : down.envelope ((config03Literal g.H false).H+1) true=D)
    (hR : g.rows.all (fun row => checkActualRow03 row U D (ticks03.take g.count))=true) : g.checked=true := by
  unfold Group03.checked
  dsimp only
  rw [hP,hN]
  simp only [hU,hD,Bool.true_and]
  exact hR

theorem micro_row_of_checked (G : GRH) {N : ℕ} {g : Group03} {row : Row03}
    (hg : g ∈ groups03) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400)
    (hcheck : g.checked=true)
    (href : (actualCell03 N g row hg hr hN hl hu).F₃ ≤ (row.reflection:ℝ)/10^10) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  unfold Group03.checked at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hmark,hplain⟩,hrows⟩ := hcheck
  have hn := actual_numeric03 ((List.all_eq_true.mp hrows) row hr)
  dsimp only at hn
  have hW : realMajor03 (((config03Literal g.H true).packedProfile (ticks03.take g.count)).2.envelope
      ((config03Literal g.H true).H+1) false) (row.lo*2/25) =
      packedMajor ((config03Literal g.H true).packedProfile (ticks03.take g.count)).2 ((config03Literal g.H true).H+1) (row.lo*2/25) := by
    funext l
    exact realMajor03_packed _ _ _ l
  rw [hW] at hn
  exact micro_cell_positive G hg hr hN he hl hu hmark hplain (fun l h => micro_core_checked hg hr h)
    (fun l h => micro_tail_checked hg hr h) href hn

theorem micro_range_of_checked (G : GRH) (hcheck : ∀ g ∈ groups03,g.checked=true)
    (href : ∀ (N : ℕ) (g : Group03) (row : Row03) (hg : g ∈ groups03) (hr : row ∈ g.rows)
      (hN : 0 < N) (he : Even N) (hl : (row.lo:ℝ)/400 ≤ log N) (hu : log N < (row.hi:ℝ)/400),
      (actualCell03 N g row hg hr hN hl hu).F₃ ≤ (row.reflection:ℝ)/10^10)
    {N : ℕ} (hN : 0 < N) (he : Even N) (hl : 21 ≤ log N) (hu : log N < (16950:ℝ)/400) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  obtain ⟨g,hg,row,hr,hl',hu'⟩ := coverage03 hl hu
  exact micro_row_of_checked G hg hr hN he hl' hu' (hcheck g hg) (href N g row hg hr hN he hl' hu')

end Second.Early
