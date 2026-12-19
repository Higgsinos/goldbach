import Chen.Intervals.S09.S09Run
import SpectralChen.Transfer.GlobalResolventForRow

/-! Within a cell the rational inequality uses its own integer row.
The two normalizations are 2^52 and 2^104. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open Real
variable {r : Row} {z : OpeningGroup}

structure Fact (r : Row) (z : OpeningGroup) : Prop where
  prime : accept z false (depth z) (lastPrime z) = true
  product : accept z true (depth z) (lastProduct z) = true
  low : r.lower z ≤ lastPrime z
  high : r.refl z ≤ lastProduct z
  band : r.lower z < r.upper z
  top : r.upper z ≤ r.k z
  fits : r.k z < z.n
  anchor : 19*z.K ≤ r.refl z
  positive : 0 < r.refl z
  cover : r.hi ≤ r.iz+3*r.iy
  late : pays (extra z.K (r.lower z)) = true
  last : pays (extra z.K (r.refl z)) = true
  anti : antiCheck z.n (r.one z) = true
  square : r.plus z ≤ 3*S
  budget : fitsBudget (r.minus z) (r.debit z) (r.tr z) r.m r.iz z.K (r.refl z) = true

theorem verify_row (hv : verify z = true) (hr : r ∈ rows) (hh : applies z r = true) : Fact r z := by
  simp only [verify,Bool.and_eq_true] at hv
  have h := List.all_eq_true.mp hv.2 r hr
  simp only [hh,Bool.not_true,Bool.false_or,Row.check,Row.indices,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hu,hb,ht,hf,ha,hp,hc⟩,ha'⟩,hb'⟩,hd⟩,hs⟩,he⟩ := h
  exact ⟨hv.1.1.2,hv.1.2,hl,hu,hb,ht,hf,ha,hp,hc,ha',hb',hd,hs,he⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem home (r : Row) (hr : r ∈ rows) : applies (s09Group (groupIndex r)) r = true := by
  have hu : rows.all (fun s => applies (s09Group (groupIndex s)) s) = true := by decide +kernel
  exact List.all_eq_true.mp hu r hr

theorem booked {D X A M Z K T : ℕ} (hk : 0 < K) (ht : 0 < T)
    (hb : fitsBudget D X A M Z K T = true) :
    val D + units X / 2 +
      1.001*0.743/0.738*val M*((Z:ℝ)/128)/((T:ℝ)*(1/K))*(1+val A) ≤ 0.997 := by
  rw [fitsBudget,decide_eq_true_eq] at hb
  have hc : (1000:ℝ)*(2*D*S+X)*(738*128*T) + 2*1001*743*M*Z*K*((S:ℝ)+A)
      ≤ 2*997*(S:ℝ)^2*(738*128*T) := by exact_mod_cast hb
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]

theorem small_square (hz : 9.875 ≤ (r.iz:ℝ)/128) (h : Fact r z) :
    (1 + val (r.plus z)) * (2/exp ((r.iz:ℝ)/128)) ≤ 0.00044 := by
  have hu : val (r.plus z) ≤ 3 := by
    rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    exact_mod_cast h.square
  have he : 18500 ≤ exp ((r.iz:ℝ)/128) := by
    have hl := log_bound (a:=79) (b:=8) (x:=18500) (by decide) (by decide) (by decide +kernel)
    norm_num at hl
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 18500)).mp (by linarith only [hl,hz])
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith

#print axioms booked
#print axioms small_square
end SignedReflection.Reciprocal.S09
