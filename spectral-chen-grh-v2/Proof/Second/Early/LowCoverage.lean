import Second.Early.LowPacket
import Second.Early.VeryShortSquare
import Second.Early.MicroCell
import Second.Flow.InfiniteMarks

/-! Exact matching of the initial two cell families to the verified
finite residue-frame packets. The low cutoff at seven is unchanged
when moved through the prime-free interval below eleven. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Rows Second.Rows.ActualDensity Second.Flow
open SignedReflection.Targets
open scoped Classical
open SpectralChen.Resolvent.Finite (prec lower log_bound)
open SpectralChen.Intervals.Rows (V)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def lowKey02 (row : Row02) : SignedReflection.Reciprocal.Micro.Row :=
  ⟨25*row.left,25*(row.left+1),38,yGrid02[row.left-224]?.getD 0,row.reflection⟩

theorem lowKey02_match : rows02.map lowKey02=(SignedReflection.Reciprocal.Micro.rows.drop 32).take 112 := by decide +kernel

theorem lowKey02_mem {row : Row02} (hr : row∈rows02) : lowKey02 row∈SignedReflection.Reciprocal.Micro.rows := by
  have h := List.mem_map_of_mem (f:=lowKey02) hr
  rw [lowKey02_match] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

def lowKey03 (row : Row03) : SignedReflection.Reciprocal.Micro.Row :=
  ⟨row.lo,row.hi,row.Z,row.Y,row.reflection⟩

def lowRows03 : List SignedReflection.Reciprocal.Micro.Row :=
  ((groups03.flatMap Group03.rows).filter (fun row=>decide (row.lo<11650))).map lowKey03

theorem lowKey03_match : lowRows03=(SignedReflection.Reciprocal.Micro.rows.drop 144).take 89 := by decide +kernel

theorem lowKey03_mem {g : Group03} {row : Row03} (hg : g∈groups03) (hr : row∈g.rows)
    (hlo : row.lo<11650) : lowKey03 row∈SignedReflection.Reciprocal.Micro.rows := by
  have h : lowKey03 row∈lowRows03 := List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g,hg,hr⟩,decide_eq_true hlo⟩)
  rw [lowKey03_match] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem low38_lt_log11 : (38:ℝ)/16<log 11 := by
  have h := SpectralChen.Intervals.Rows.Quadratic.Mark.log_lower (by norm_num : (0:ℝ)<11) 111
  norm_num at h ⊢
  linarith

theorem low38_set : lowPrimes ((38:ℝ)/16)=({3,5,7}:Finset ℕ) := by
  have h7 : (7:ℝ)≤exp (38/16) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<7)).mp
    (log_bound (x:=7) (a:=38) (b:=16) (by decide) (by decide) (by decide +kernel))
  have h11 : exp ((38:ℝ)/16)<11 := (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<11)).mp low38_lt_log11
  rw [lowPrimes_between h7 h11]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem V_of_lowPrimes (N : ℕ) (Z : ℝ) :
    V N (exp Z) = ∏ p∈(lowPrimes Z).filter (fun p=>¬p∣N),(1-1/((p:ℝ)-1)) := by
  unfold V lowPrimes
  rw [filter_filter]
  apply prod_congr
  · ext p
    simp only [mem_filter]
    tauto
  · intro p hp
    rfl

theorem low02_reflected_fee (G : GRH) (N : ℕ) (row : Row02) (hr : row∈rows02) (hN : 0<N) (he : Even N)
    (hl : (row.left:ℝ)/16≤log N) (hu : log N<((row.left+1:ℕ):ℝ)/16) :
    (actualCell02 N row hr hN hu).F₃≤(row.reflection:ℝ)/scale02 := by
  let key := lowKey02 row
  let c := actualCell02 N row hr hN hu
  have hlo : (key.lo:ℝ)/400≤log N := by unfold key lowKey02; push_cast; linarith
  have hhi : log N≤(key.hi:ℝ)/400 := by unfold key lowKey02; push_cast at hu ⊢; linarith
  have hcut : ∀ q : ℕ,q.Prime → c.Z<log q → (key.iz:ℝ)/16<log q := by
    intro q hq hz
    have h11 := prime_above02 hq hz
    have hh : (11:ℝ)≤q := by exact_mod_cast h11
    exact low38_lt_log11.trans_le (log_le_log (by norm_num) hh)
  have hY : c.Y=(key.iy:ℝ)/16 := rfl
  have hB : c.b=(key.hi:ℝ)/400 := by
    change ((row.left+1:ℕ):ℝ)/16=((25*(row.left+1):ℕ):ℝ)/400
    push_cast
    ring
  have hNorm : c.Bstar=((N:ℝ)/6)*V N (exp ((key.iz:ℝ)/16)) := by
    change ((N:ℝ)/6)*activeSurvival N Z02=((N:ℝ)/6)*V N (exp ((38:ℝ)/16))
    rw [activeSurvival_eq_V N Z02,V_of_lowPrimes N Z02,V_of_lowPrimes N (38/16),low02_set,low38_set]
  exact row_low_reflected G (lowKey02_mem hr) N hN hlo hhi c hcut hY hB hNorm

theorem low03_reflected_fee (G : GRH) (N : ℕ) (g : Group03) (row : Row03) (hg : g∈groups03) (hr : row∈g.rows)
    (hN : 0<N) (he : Even N) (hl : (row.lo:ℝ)/400≤log N) (hu : log N<(row.hi:ℝ)/400)
    (hlo : row.lo<11650) : (actualCell03 N g row hg hr hN hl hu).F₃≤(row.reflection:ℝ)/10^10 := by
  let c := actualCell03 N g row hg hr hN hl hu
  let key := lowKey03 row
  have hcut : ∀ q : ℕ,q.Prime → c.Z<log q → (key.iz:ℝ)/16<log q := by intro q hp hq; exact hq
  have hY : c.Y=(key.iy:ℝ)/16 := rfl
  have hB : c.b=(key.hi:ℝ)/400 := rfl
  have hNorm : c.Bstar=((N:ℝ)/6)*V N (exp ((key.iz:ℝ)/16)) := by
    change ((N:ℝ)/6)*activeSurvival N ((row.Z:ℝ)/16)=_
    rw [activeSurvival_eq_V]
    rfl
  have hh := row_low_reflected G (lowKey03_mem hg hr hlo) N hN hl hu.le c hcut hY hB hNorm
  change c.F₃≤(row.reflection:ℝ)/10^10
  convert hh using 1 <;> norm_num [lowKey03]

end Second.Early




