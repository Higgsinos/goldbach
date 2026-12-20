import Second.Early.FortyNumeric
import Second.Early.FortyFinalCredit

/-! The grouped certificate carries precisely the row envelopes used in
the physical forty-two through fifty-six count. -/
namespace Second.Early
open Second.Flow SpectralChen.Lanes Real
open SignedReflection.Targets

def Group45.checked (g : Group45) : Bool :=
  let ts := ticks45.take g.count
  let cp := config45Literal g.H true
  let cn := config45Literal g.H false
  let p := cp.packedProfile ts
  let n := cn.packedProfile ts
  p.1 && n.1 && g.rows.all (fun row => checkActualRow45 row
    (p.2.envelope (cp.H+1) false) (n.2.envelope (cn.H+1) true))

theorem Group45.checked_of_snapshots (g : Group45) (up down : PackedGrid) (U D : ℕ)
    (hP : (config45Literal g.H true).packedProfile (ticks45.take g.count)=(true,up))
    (hN : (config45Literal g.H false).packedProfile (ticks45.take g.count)=(true,down))
    (hU : up.envelope ((config45Literal g.H true).H+1) false=U)
    (hD : down.envelope ((config45Literal g.H false).H+1) true=D)
    (hR : g.rows.all (fun row => checkActualRow45 row U D)=true) : g.checked=true := by
  unfold Group45.checked
  dsimp only
  rw [hP,hN]
  simp only [hU,hD,Bool.true_and]
  exact hR

theorem forty_row_of_checked (G : GRH) {N : ℕ} {g : Group45} {row : Row45}
    (hg : g ∈ groups45) (hr : row ∈ g.rows) (hN : 0 < N) (he : Even N)
    (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128)
    (hcheck : g.checked=true)
    (href : let c := actualCell45 N g row hg hr hN hl hu
      c.F₃ ≤ (row.reflection:ℝ)/10^12+0.0025+inactiveMark N c.Z c.Y/2) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  unfold Group45.checked at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hmark,hplain⟩,hrows⟩ := hcheck
  have hv : 0 < row.v := by
    have h : groups45.all (fun g => g.rows.all (fun r => decide (0<r.v)))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) g hg)) row hr)
  have hn := actual_numeric45 hv ((List.all_eq_true.mp hrows) row hr)
  exact forty_cell_positive_credited G hg hr hN he hl hu hmark hplain href hn

theorem forty_range_of_checked (G : GRH) (hcheck : ∀ g ∈ groups45,g.checked=true)
    (href : ∀ (N : ℕ) (g : Group45) (row : Row45) (hg : g ∈ groups45) (hr : row ∈ g.rows)
      (hN : 0 < N) (he : Even N) (hl : (row.lo:ℝ)/128 ≤ log N) (hu : log N < (row.hi:ℝ)/128),
      let c := actualCell45 N g row hg hr hN hl hu
      c.F₃ ≤ (row.reflection:ℝ)/10^12+0.0025+inactiveMark N c.Z c.Y/2)
    {N : ℕ} (hN : 0 < N) (he : Even N) (hl : (5411:ℝ)/128 ≤ log N) (hu : log N < 56) :
    0 < SignedReflection.Rj N 1+SignedReflection.Rj N 2 := by
  obtain ⟨g,hg,row,hr,hl',hu'⟩ := coverage45 hl hu
  exact forty_row_of_checked G hg hr hN he hl' hu' (hcheck g hg) (href N g row hg hr hN he hl' hu')

end Second.Early
