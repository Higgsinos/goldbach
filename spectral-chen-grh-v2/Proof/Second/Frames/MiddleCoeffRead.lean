import Second.Frames.MiddleMomentDelta
import Second.Frames.MiddlePrefixRead
import Second.Frames.ExpNegative

/-! Directed reading of the scalar grouped block prices. All coefficients
of the log moments are positive and the frequency decay is rounded above. -/
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (prec lower inverse_bound)
set_option maxHeartbeats 1500000

def middleConstantsRat (k : Fin 3) : ℚ×ℚ×ℚ×ℚ×ℚ×ℚ :=
  if k.val=0 then ⟨0.492,0.22,1.260570316,1.722774646,1.876631472,3.828234977⟩
  else if k.val=1 then ⟨0.465,0.162,1.243934285,1.667680046,1.825951765,3.610184921⟩
  else ⟨0.446,0.12,1.231603236,1.628060302,1.789655764,3.458389377⟩

def middleConstantsAt (k : Fin 3) : MiddleConstants :=
  if k.val=0 then MiddleConstants.low else if k.val=1 then MiddleConstants.middle else MiddleConstants.high

theorem middleConstantsAt_checked (k : Fin 3) : (middleConstantsAt k).checked := by
  fin_cases k <;> first | exact constants_low_checked | exact constants_middle_checked | exact constants_high_checked

def coeffPRat (J R₂ R₄ : ℚ) (i : ℕ) : ℚ :=
  if i=0 then 0.259*(R₂^2+max 0 (R₄-R₂^2))+1.296*R₂*J+1.884*J^2
  else if i=1 then (0.518*R₂+1.296*J)*J else 0.259*J^2

def coeffBlockRat (half : Bool) (k : Fin 3) (i : ℕ) : ℚ :=
  let (J,_,r₂,r₄,s₂,s₄):=middleConstantsRat k
  (if half then 0.577350269190 else 1)*(4/3)*coeffPRat J r₂ r₄ i+
  (if half then 0.258198889748 else 1)*(8/3)*coeffPRat J s₂ s₄ i

theorem invsqrt3_bound : 1/√(3:ℝ)≤0.577350269190 := by
  rw [div_le_iff₀ (sqrt_pos.2 (by norm_num : (0:ℝ)<3))]
  have h: (1/0.577350269190:ℝ)≤√3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ((div_le_iff₀ (by norm_num : (0:ℝ)<0.577350269190)).mp h).trans_eq (by ring)

theorem invsqrt15_bound : 1/√(15:ℝ)≤0.258198889748 := by
  rw [div_le_iff₀ (sqrt_pos.2 (by norm_num : (0:ℝ)<15))]
  have h: (1/0.258198889748:ℝ)≤√15 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ((div_le_iff₀ (by norm_num : (0:ℝ)<0.258198889748)).mp h).trans_eq (by ring)

theorem coeffBlockRat_read (half : Bool) (k : Fin 3) {i : ℕ} (hi : i≤2) :
    coeffBlock half (middleConstantsAt k) i≤(coeffBlockRat half k i:ℝ) := by
  have h3 :=invsqrt3_bound
  have h15:=invsqrt15_bound
  have eq3 : 4/(3*√(3:ℝ))=(4/3)*(1/√3) := by simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring
  have eq15 : 8/(3*√(15:ℝ))=(8/3)*(1/√15) := by simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring
  have h : 4/(3*√(3:ℝ))≤0.577350269190*(4/3) := by rw [eq3]; nlinarith only [h3]
  have h' : 8/(3*√(15:ℝ))≤0.258198889748*(8/3) := by rw [eq15]; nlinarith only [h15]
  fin_cases k <;> cases half <;> interval_cases i <;>
    norm_num [coeffBlock,coeffBlockRat,coeffP,coeffPRat,middleConstantsAt,middleConstantsRat,MiddleConstants.low,MiddleConstants.middle,MiddleConstants.high,Moment.price] at * <;>
    first | positivity | linarith only [h,h']

def quotientModeMajor (rs : List QuotientBlock) (half omit7 : Bool) (k : Fin 3) : ℚ :=
  ∑ i∈range 3,coeffBlockRat half k i*(quotientPrice rs half omit7 i:ℚ)/(middleScale:ℚ)^3

theorem quotientModeMajor_read {U : ℕ} {rs : List QuotientBlock} (hr : blocksCover U 0 rs)
    (hv : ∀ r∈rs,r.valid) (half omit7 : Bool) (k : Fin 3) :
    (∑ i∈range 3,coeffBlock half (middleConstantsAt k) i*quotientTriple (midRealWeight half) omit7 U i)≤
      (quotientModeMajor rs half omit7 k:ℝ) := by
  unfold quotientModeMajor
  push_cast
  apply sum_le_sum
  intro i hi
  have hi':i≤2 := by have h:=mem_range.mp hi;omega
  have hcoeff:=coeffBlock_nonneg _ (middleConstantsAt_checked k) half i
  have hsum:=quotientTriple_price hr hv hi' half omit7
  have hcoeff':=coeffBlockRat_read half k hi'
  refine (mul_le_mul hcoeff' hsum ?_ (hcoeff.trans hcoeff')).trans_eq ?_
  · unfold quotientTriple
    apply sum_nonneg
    intro g hg
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg (midRealWeight_nonneg _ _) (midRealWeight_nonneg _ _)) (midRealWeight_nonneg _ _)) (pow_nonneg (by linarith [log_natCast_nonneg g,log_natCast_nonneg j,log_natCast_nonneg t]) _)
  · ring

end
end Second.Frames



