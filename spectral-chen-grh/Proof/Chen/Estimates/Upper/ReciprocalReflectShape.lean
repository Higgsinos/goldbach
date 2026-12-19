import Chen.Estimates.Upper.ReciprocalFastMain
import SpectralChen.Clocks.GlobalLaneTransfer
import Chen.Intervals.S09.S09Run

noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered Real
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Row
def left (r : Row) := (r.lo:ℝ)/128
def time (r : Row) := (r.lo:ℝ)/256
def ξ (r : Row) (z : OpeningGroup) := (r.refl z:ℝ)*(1/z.K)

def shapeOK (r : Row) : Bool := decide
  (13568 ≤ r.lo ∧ r.hi ≤ 588800 ∧ 20*r.hi ≤ 21*r.lo ∧ 10*r.iz ≤ r.lo ∧
   r.lo ≤ 5*(r.iy-2) ∧ 2*(r.hi-r.iy) ≤ 17*r.iz ∧ 2*r.iy+r.iz ≤ r.hi ∧
   100*(r.hi-r.iz-r.iy+2) ≤ 181*(r.iy-2) ∧ 2^52 ≤ 5*r.m)

theorem all_shapes : rows.all shapeOK = true := by decide +kernel

lemma val_eq (n : ℕ) : val n = (n:ℝ)/2^52 := by
  rw [val,SpectralChen.Lanes.S,Nat.cast_pow,Nat.cast_ofNat]

variable (r : Row)

structure Shape : Prop where
  small : 106 ≤ r.left
  upper : (r.hi:ℝ)/128 ≤ 4600
  height : (r.hi:ℝ)/128 ≤ 1.05*r.left
  short : (r.iz:ℝ)/128 ≤ r.left/10
  long : r.left/5 ≤ (r.iy:ℝ)/128-1/64
  survival : 2*((r.hi:ℝ)/128-(r.iy:ℝ)/128) ≤ 17*((r.iz:ℝ)/128)
  order : (r.iy:ℝ)/128 ≤ (r.hi:ℝ)/128-(r.iz:ℝ)/128-(r.iy:ℝ)/128
  span : (r.hi:ℝ)/128-(r.iz:ℝ)/128-(r.iy:ℝ)/128+1/64 ≤ 1.81*((r.iy:ℝ)/128-1/64)
  mass : 0.20 ≤ val r.m

lemma shape (hr : r ∈ rows) : r.Shape := by
  have h := List.all_eq_true.mp all_shapes r hr
  unfold shapeOK at h
  obtain ⟨a,b,c,d,e,f,g,j,m⟩ := of_decide_eq_true h
  have a' : (13568:ℝ) ≤ r.lo := by exact_mod_cast a
  have b' : (r.hi:ℝ) ≤ 588800 := by exact_mod_cast b
  have c' : 20*(r.hi:ℝ) ≤ 21*r.lo := by exact_mod_cast c
  have d' : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast d
  have e' : (r.lo:ℝ)+10 ≤ 5*r.iy := by exact_mod_cast (show r.lo+10 ≤ 5*r.iy by omega)
  have f' : 2*(r.hi:ℝ) ≤ 17*r.iz+2*r.iy := by
    exact_mod_cast (show 2*r.hi ≤ 17*r.iz+2*r.iy by omega)
  have g' : 2*(r.iy:ℝ)+r.iz ≤ r.hi := by exact_mod_cast g
  have j' : 100*(r.hi:ℝ)+562 ≤ 100*r.iz+281*r.iy := by
    exact_mod_cast (show 100*r.hi+562 ≤ 100*r.iz+281*r.iy by omega)
  have m' : (2:ℝ)^52 ≤ 5*r.m := by exact_mod_cast m
  constructor
  · unfold left; linarith only [a']
  · linarith only [b']
  · unfold left; linarith only [c']
  · unfold left; linarith only [d']
  · unfold left; linarith only [e']
  · linarith only [f']
  · linarith only [g']
  · linarith only [j']
  · rw [val_eq, le_div_iff₀ (by positivity : (0:ℝ) < 2^52)]
    linarith only [m']

def cell (hr : r ∈ rows) : Cell where
  Z := r.iz/128
  Y := r.iy/128
  b := r.hi/128
  h := 1/64
  hpos := by norm_num
  bmin := by
    have h : (13568:ℝ) ≤ r.hi := by exact_mod_cast (row_sound hr).1.hb
    linarith
  zy := by
    have h := r.shape hr
    linarith only [h.short,h.long,h.small]

lemma fits (hr : r ∈ rows) : Window.Fast.Fits (r.cell hr) r.hi r.iz r.iy :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma time_eq : r.time = r.left/2 := by unfold time left; ring

lemma k_fit {z : OpeningGroup} (hk : 0 < z.K) : (r.k z:ℝ)*(1/z.K) ≤ r.time := by
  have h : (↑(r.k z):ℝ)*256 ≤ (r.lo:ℝ)*z.K := by exact_mod_cast Nat.div_mul_le_self (r.lo*z.K) 256
  rw [time,←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact h

lemma ξ_fit {z : OpeningGroup} (hk : 0 < z.K) (hr : r ∈ rows) :
    (r.iz:ℝ)/128 ≤ r.ξ z ∧ r.ξ z ≤ r.left/5 := by
  have h₁ : (↑(r.refl z):ℝ)*12800 ≤ (r.lo:ℝ)*z.K*19 := by
    exact_mod_cast Nat.div_mul_le_self (r.lo*z.K*19) 12800
  have h₂ : (r.lo:ℝ)*z.K*19 < ((r.refl z:ℝ)+1)*12800 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < 12800 by decide)).mp (Nat.lt_succ_self (r.refl z))
  have h₃ : (1:ℝ) ≤ z.K := by exact_mod_cast hk
  have hp : 0 < (z.K:ℝ) := by positivity
  have h₄ := (r.shape hr).small
  have h₅ := (r.shape hr).short
  unfold left at h₄ h₅
  rw [ξ,←div_eq_mul_one_div,left,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ hp.le,mul_le_mul_of_nonneg_right h₅ hp.le]
  · linarith only [h₁,mul_nonneg (Nat.cast_nonneg r.lo) hp.le]

end Row
end SignedReflection.Reciprocal.S09
