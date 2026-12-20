import Second.Early.ShortBesselRows
import Second.Early.Data03
import Chen.Estimates.Early.ReciprocalHighRows

/-! The small-frame price table is matched simultaneously to the true
ordinary row, the original independently priced ordered window, and
its short mass, spacing and spectral conductor coefficients. -/
namespace Second.Early.ShortBesselRows

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev Key := ℕ×ℕ×ℕ×ℕ×ℕ
abbrev SourceKey := List ℕ

def ordinaryKey (r : ShortBesselRow) : Key := (r.lo,r.hi,r.iz,r.iy,r.rowFee)
def actualKey (r : Row03) : Key := (r.lo,r.hi,r.Z,r.Y,r.reflection)
def lateKeys : List Key := ((groups03.flatMap Group03.rows).filter (fun r=>decide (11650≤r.lo))).map actualKey

theorem ordinary_match : lateKeys=rows.map ordinaryKey := by decide +kernel

theorem for_actual_row {g : Group03} {row : Row03} (hg : g∈groups03) (hr : row∈g.rows)
    (hlo : 11650≤row.lo) : ∃ r∈rows,r.lo=row.lo ∧ r.hi=row.hi ∧ r.iz=row.Z ∧ r.iy=row.Y ∧ r.rowFee=row.reflection := by
  have h : actualKey row∈lateKeys := List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g,hg,hr⟩,decide_eq_true hlo⟩)
  rw [ordinary_match] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,hr,by simpa [ordinaryKey,actualKey] using he⟩

def sourceKey (r : ShortBesselRow) : SourceKey := [r.lo,r.hi,r.iz,r.iy,r.sigma,r.beta,r.J,r.B,r.m]

def oldSourceKey (p : SpectralChen.Intervals.Rows.Ordered.Lower.Row) : SourceKey :=
    [p.lo,p.hi,p.iz,p.iy,p.s,p.o,p.t,p.deficit,SignedReflection.Reciprocal.Micro.highM p]

theorem source_match : rows.map sourceKey=SpectralChen.Intervals.Rows.Ordered.Micro.current.map oldSourceKey := by decide +kernel

theorem for_source {r : ShortBesselRow} (hr : r∈rows) :
    ∃ p∈SpectralChen.Intervals.Rows.Ordered.Micro.current,
      p.lo=r.lo ∧ p.hi=r.hi ∧ p.iz=r.iz ∧ p.iy=r.iy ∧ p.s=r.sigma ∧ p.o=r.beta ∧ p.t=r.J ∧
        p.deficit=r.B ∧ SignedReflection.Reciprocal.Micro.highM p=r.m := by
  have hm := List.mem_map_of_mem (f:=sourceKey) hr
  rw [source_match] at hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  exact ⟨p,hp,by simpa [sourceKey,oldSourceKey] using he⟩

end Second.Early.ShortBesselRows

