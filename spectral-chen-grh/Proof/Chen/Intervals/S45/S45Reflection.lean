import Chen.Intervals.S45.S45Bounds
import Chen.Intervals.S678.S678Reflection
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SignedReflection.Reciprocal.Lower (Quote norm C norm_pos norm_nn coefficient reprice)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos tripleWeight)
open S09 (Row)
open Real
open SignedReflection.Targets (GRH)
open Clock (P)
set_option maxHeartbeats 1200000
variable {r : Row} {z : OpeningGroup} {t : Quote} {N a : ℕ} {d : ℝ}

namespace Place
variable (p : Place r z a t)
include p

theorem ratio (G : GRH) (hd : 0 ≤ d) :
    coefficient r t d ≤ d * norm t.w / norm t.v * val r.m := by
  have hl := norm_pos p.pos
  have hv := p.boundLo G
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (p.boundHi G) hd) (hl.le.trans hv)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hd (norm_nn _)) hl hv)) (val_nonneg _)

end Place

theorem no_rebate_bound (G : GRH) (p : Notes r z a t) :
    coefficient r t (1 + 1.1*exp (-(r.iz/128))) ≤ norm t.r := by
  have hp := p.toPlace.costExp
  have hv : (0:ℝ) < t.v := by exact_mod_cast p.pos
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  have hS := SpectralChen.Lanes.positive
  have h' := p.ratio_ok
  have hh : (10*(C:ℝ)+11*t.e)*t.w*r.m ≤ 10*(t.r:ℝ)*t.v*S := by exact_mod_cast h'
  apply (p.toPlace.ratio G (by positivity)).trans
  have he : 1 + 1.1 * exp (-((r.iz:ℝ)/128)) ≤ 1 + 1.1 * norm t.e := by linarith only [hp]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nn _)) (norm_nn _)) (val_nonneg _))
  unfold SignedReflection.Reciprocal.Lower.norm val
  field_simp
  linarith only [hh]

theorem reflect (G : GRH) (hr : r ∈ S45.rows) (p : Notes r z a t)
    (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      norm t.r*(1+val (partner r z t)) + Middle.rebate N (r.iz/128) (r.iy/128) / 2 + 1/10^9 := by
  apply (S45.reflected (z:=z) (j:=t.j) (m:=degree) (R:=t.j) G hr p.valid p.cert p.grid
    p.product le_rfl p.fits p.paid p.jmin p.refl p.time p.hi p.gap p.weight p.mass hn ha hb).trans
  apply add_le_add _ le_rfl
  let A := 1+val (partner r z t)
  let x := coefficient r t 1*A
  have hA : 0 ≤ A := add_nonneg zero_le_one (val_nonneg _)
  have hx : 0 ≤ x := by
    have hw : 0 ≤ v (P ((t.j:ℝ)/32) ++ seven) := by
      have hk : 4 ≤ (t.j:ℝ)/32 := by
        have hh : (512:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
        have ht : (r.iz:ℝ) ≤ 4*t.j := by exact_mod_cast p.refl
        linarith
      exact (prob_range (N:=1) (Clock.P_seven_nodup _) (fun q hq =>
        ((Small.mem_seven_four hk).mp hq).2.1)).2.2.le
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_one hw)
      ((norm_nn _).trans (p.toPlace.boundLo G))) (val_nonneg _)) hA
  have he (d : ℝ) : coefficient r t d*A = d*x := by
    unfold x coefficient
    ring
  have ht := mul_le_mul_of_nonneg_right (no_rebate_bound G p) hA
  rw [he] at ht
  change coefficient r t (Middle.refined N (r.iz/128) (r.iy/128))*A ≤ _
  rw [he,Middle.refined]
  exact reprice hx (exp_pos _).le (Middle.rebate_nonneg _ _ _) ht (cap p.money)

#print axioms reflect
end SignedReflection.Reciprocal.Tiny
