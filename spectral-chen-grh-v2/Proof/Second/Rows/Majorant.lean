import Second.Rows.Counting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The reflected quadratic weight majorizes the true completed-prime
weight, by the positive tail of the logarithm series. -/
noncomputable section
namespace Second.Rows

open Finset

theorem log_poly_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Real.log (1-x) ≤ -(x+x^2/2+x^3/3+x^4/4) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by simpa [abs_of_nonneg hx])
  have h := hs.summable.sum_le_tsum (range 4) (fun n _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [sum_range_succ] at h
  linarith

theorem reflectedWeight_majorizes {N t : ℕ} {b : ℝ}
    (ht : t ∈ sample N) (hb : Real.log N ≤ b) (hb' : 0 < b) :
    weight N t ≤ reflectedWeight N t b := by
  obtain ⟨hlt,hp,_,_,hm⟩ := mem_sample.mp ht
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  let x : ℝ := ((N-t:ℕ):ℝ)/N
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have xeq : (t:ℝ)/N = 1-x := by
    dsimp [x]
    rw [Nat.cast_sub hlt.le]
    field_simp [hN.ne']
    <;> ring
  have hx' : x < 1 := by
    have h := div_pos ht0 hN
    rw [xeq] at h
    linarith
  have hw : 0 ≤ w x := by unfold w; positivity
  have hsym : w ((t:ℝ)/N) = w x := by rw [xeq]; unfold w; ring
  have hlog : Real.log t = Real.log N + Real.log (1-x) := by
    rw [← xeq, Real.log_div ht0.ne' hN.ne']
    ring
  have hlog' := log_poly_bound hx0 hx'
  have hmul : Real.log t ≤ b-(x+x^2/2+x^3/3+x^4/4) := by linarith
  unfold weight reflectedWeight
  rw [hsym]
  change Real.log t*w x ≤ b*W b x
  calc
    _ ≤ (b-(x+x^2/2+x^3/3+x^4/4))*w x := mul_le_mul_of_nonneg_right hmul hw
    _ = _ := by
      unfold W
      field_simp [hb'.ne']
      <;> ring

namespace Cell
variable {N : ℕ} (c : Cell N)

theorem majorizes (hb : 0 < c.b) (t : ℕ) (ht : t ∈ sample N) :
    weight N t ≤ reflectedWeight N t c.b :=
  reflectedWeight_majorizes ht c.log_le_b hb

theorem comparison_real_weight (hb : 0 < c.b) :
    c.observed-(1+2*c.θ)*c.F₃-6*c.θ*c.G₃ ≤
      Real.log N * ((SignedReflection.Rj N 1 + SignedReflection.Rj N 2 : ℕ) : ℝ)/(4*c.Bstar) :=
  c.comparison (c.majorizes hb)

theorem positive_count_real_weight (hb : 0 < c.b)
    (hpositive : 0 < c.observed-(1+2*c.θ)*c.F₃-6*c.θ*c.G₃) :
    0 < SignedReflection.Rj N 1 + SignedReflection.Rj N 2 :=
  c.positive_count (c.majorizes hb) hpositive

end Cell
end Second.Rows
