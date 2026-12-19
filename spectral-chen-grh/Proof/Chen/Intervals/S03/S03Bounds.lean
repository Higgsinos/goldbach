import Chen.Intervals.S03.S03Run
import SpectralChen.Prime.GlobalMicroMod
import SpectralChen.Prime.GlobalMicroStar
import SpectralChen.Prime.GlobalHalfSquare
import SpectralChen.Prime.GlobalMiddleSquare

/-! Conversion from the integer comparison to the normalized weighted
row. The same R controls both the two-residue price and the tail. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Resolvent.Finite (prec lower vNum vDen inverse_bound ratio)
open SpectralChen.Resolvent.Finite.Micro (segment_ok Table)
open SpectralChen.Intervals.Rows.Ordered.Grid (up_le)
open SpectralChen.Intervals.Rows (V B B_pos)
open SpectralChen.Intervals.Rows.Quadratic (classes density_factor)
open Real SignedReflection.Targets
set_option maxHeartbeats 1800000

variable {r : Row} {x d N : ℕ}
def Z (r : Row) := (r.iz:ℝ)/16
def Y (r : Row) := (r.iy:ℝ)/16
def T (r : Row) := (r.cut:ℝ)/32
def base (r : Row) := SpectralChen.Resolvent.v r.plain.primes
def expense (r : Row) := val r.R * (36*val r.root + 1.1*val r.tail)
def refund (r : Row) := (r.m:ℝ)/10000000000

structure Conditions (r : Row) : Prop where
  low : 8400 ≤ r.lo
  high : r.hi ≤ 17200
  start : 40 ≤ r.iz
  stop : r.iz ≤ 69
  exactHi : 25 ∣ r.hi
  pair : 50*(r.iy+r.iz) ≤ r.lo
  cover : r.hi ≤ 25*(r.iz+3*r.iy)
  width : r.j ≤ r.k
  threshold : 200 ≤ r.cut
  inside : r.i ≤ 2*r.cut
  fits : r.k < r.plain.n
  fits' : r.k < r.tagged.n
  root_pos : 0 < lower r.lo 800
  tail_pos : 0 < lower r.cut 32
  plain_ok : r.plain.check = true
  tag_ok : r.tagged.check = true
  balance : r.balance = true

theorem decode (h : r.paid = true) : Conditions r := by
  simp only [paid,shape,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩,u⟩,v⟩,w⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,u,v,w⟩

theorem small_exp (hd : 0 < d) (hh : 0 < lower x d) :
    exp (-((x:ℝ)/d)) ≤ val (smallExp x d) := by
  have h := SpectralChen.Intervals.Rows.Ordered.Grid.up_le (S*prec) (lower x d) hh
  rw [div_le_iff₀ (by positivity)] at h
  rw [val,le_div_iff₀ SpectralChen.Lanes.positive,mul_comm]
  apply inverse_bound hd
  rw [smallExp]
  exact_mod_cast h

theorem Z_eq (r : Row) : r.Z = (r.i:ℝ)/64 := by unfold Z i; push_cast; ring
theorem Y_eq (r : Row) : r.Y = (r.j:ℝ)/64 := by unfold Y j; push_cast; ring
theorem cut_eq (r : Row) : 2*r.cut = min 832 r.j := by
  unfold cut j
  omega

theorem T_eq (r : Row) : r.T = (↑(min 832 r.j):ℝ)/64 := by
  rw [←cut_eq,T,Nat.cast_mul]; push_cast;ring

theorem T_le (r : Row) : r.T ≤ r.Y := by
  rw [r.T_eq,r.Y_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by norm_num)

namespace Conditions
variable (h : Conditions r)
include h

theorem budget :
    val r.D + (units r.full + units r.twice)/2 + r.expense + r.refund ≤ 0.999 := by
  have hb := h.balance
  unfold Row.balance at hb
  have hv := of_decide_eq_true hb
  unfold cost at hv
  have hh : (1000:ℝ)*((10*r.D*S + 5*((r.full:ℝ)+r.twice) + r.R*(360*r.root+11*r.tail))*
    10000000000 + 10*r.m*(S:ℝ)^2) ≤ 999*10*10000000000*(S:ℝ)^2 := by exact_mod_cast hv
  have hs := SpectralChen.Lanes.positive
  unfold expense refund val units
  field_simp
  linarith only [hh]

theorem base_min : 3 ≤ 21 * r.base := (segment_ok h.start h.stop).2.2.2.2

theorem base_pos : 0 < r.base := by linarith only [h.base_min]

theorem expZ : 12 ≤ exp r.Z := (segment_ok h.start h.stop).1

theorem density (N : ℕ) : classes N * r.base ≤ V N (exp r.Z) := by
  obtain ⟨h₁,_,hd,he,_⟩ := segment_ok h.start h.stop
  exact density_factor N (by linarith only [h.expZ]) hd he le_rfl

theorem rate (N : ℕ) : r.base ≤ V N (exp r.Z) := by
  have hh : 1 ≤ (classes N:ℝ) := by unfold classes; split <;> norm_num
  exact (le_mul_of_one_le_left h.base_pos.le hh).trans (h.density N)

theorem price : (r.hi:ℝ)/400/(4*r.base) ≤ val r.R := by
  obtain ⟨_,_,_,hc,_⟩ := segment_ok h.start h.stop
  obtain ⟨hn,hd,he⟩ := ratio (I:=r.plain.primes) (fun p hp => ((hc p).mp hp).2.1)
  have hu := SpectralChen.Intervals.Rows.Ordered.Grid.up_le
    (S*r.hi*vDen r.plain.primes) (1600*vNum r.plain.primes) (by positivity)
  have hs := SpectralChen.Lanes.positive
  rw [base,he,R,val,le_div_iff₀ hs]
  apply le_trans _ hu
  push_cast
  field_simp
  exact le_of_eq (by ring)

omit h in
theorem timing (ha : r.lo/400 ≤ log N) :
    (r.k:ℝ)*(1/(64:ℝ)) ≤ log N/2 := by
  have hh : (r.k:ℝ)*25 ≤ r.lo*2 := by exact_mod_cast Nat.div_mul_le_self (r.lo*2) 25
  linarith only [ha,hh]

theorem root_price (ha : r.lo/400 ≤ log N) (hn : 0 < N) : 1/√N ≤ val r.root := by
  have he := small_exp (by decide : 0 < 800) h.root_pos
  rw [Nat.cast_ofNat] at he
  rw [← exp_log (show 0 < √N by positivity),one_div,←exp_neg,log_sqrt (Nat.cast_nonneg _)]
  exact (exp_le_exp.mpr (by linarith only [ha] : -(log N/2) ≤ -((r.lo:ℝ)/800))).trans he

theorem tail_price : exp (-r.T) ≤ val r.tail := by
  have he := small_exp (by decide : 0 < 32) h.tail_pos
  rw [Nat.cast_ofNat] at he
  exact he

end Conditions
#print axioms Conditions.budget
#print axioms Conditions.price
end SignedReflection.Reciprocal.Micro.Row
