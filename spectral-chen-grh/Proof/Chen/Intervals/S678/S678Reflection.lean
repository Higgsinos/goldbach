import Chen.Intervals.S678.S678Budget
import Chen.Estimates.Middle.ReciprocalSmallEarlyReflect
import Chen.Estimates.Middle.ReciprocalSmallReflect

/-! The reflected charge is carried with the credit for q dividing N.
The excess in its coefficient is at most half the omitted prime mass. -/
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos tripleWeight)
open S09 (Row)
open Real
open SignedReflection.Targets (GRH)
open Clock (P)
set_option maxHeartbeats 1200000
variable {r : Row} {z : OpeningGroup} {t : Quote} {N : ℕ} {d : ℝ}

def coefficient (r : Row) (t : Quote) (d : ℝ) :=
  d * v (P ((t.j:ℝ)/32) ++ seven) / v (P ((r.iz:ℝ)/128) ++ seven) * val r.m

namespace Place
variable (p : Place r z t)
include p

theorem ratio (G : GRH) (hd : 0 ≤ d) :
    coefficient r t d ≤ d * norm t.w / norm t.v * val r.m := by
  have hl := norm_pos p.pos
  have hv := p.boundLo G
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (p.boundHi G) hd) (hl.le.trans hv)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hd (norm_nn _)) hl hv)) (val_nonneg _)

end Place

theorem surcharge_bound (G : GRH) (p : Notes true r z t) :
    coefficient r t (Middle.surcharge (r.hi/128) (r.iz/128)) ≤ norm t.r := by
  have hp := p.toPlace.costExp
  have hz : (0:ℝ) < r.iz := by exact_mod_cast (show 0 < r.iz by have := p.zmin; omega)
  have hv : (0:ℝ) < t.v := by exact_mod_cast p.pos
  have hC := scale_pos
  have hS := SpectralChen.Lanes.positive
  have h' := (middle_ok p).2.2.2.2.2.2
  have hh : ((r.iz:ℝ)*C + (r.hi+2*(r.iz:ℝ))*t.e)*t.w*r.m ≤
      (t.r:ℝ)*r.iz*t.v*S := by exact_mod_cast h'
  apply (p.toPlace.ratio G (by unfold Middle.surcharge; positivity)).trans
  unfold Middle.surcharge
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hp (by positivity))) (norm_nn _)) (norm_nn _)) (val_nonneg _))
  unfold norm val
  field_simp
  linarith only [hh]

theorem no_rebate_bound (G : GRH) (p : Notes false r z t) :
    coefficient r t (1 + 1.1*exp (-(r.iz/128))) ≤ norm t.r := by
  have hp := p.toPlace.costExp
  have hv : (0:ℝ) < t.v := by exact_mod_cast p.pos
  have hC := scale_pos
  have hS := SpectralChen.Lanes.positive
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h'⟩ := earlier_ok p
  have hh : (10*(C:ℝ)+11*t.e)*t.w*r.m ≤ 10*(t.r:ℝ)*t.v*S := by exact_mod_cast h'
  apply (p.toPlace.ratio G (by positivity)).trans
  have he : 1 + 1.1 * exp (-((r.iz:ℝ)/128)) ≤ 1 + 1.1 * norm t.e := by linarith only [hp]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nn _)) (norm_nn _)) (val_nonneg _))
  unfold norm val
  field_simp
  linarith only [hh]

theorem reprice {x e d f : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (hd : 0 ≤ d) (hf : (1+1.1*e)*x ≤ f) (hm : f ≤ 0.4) :
    (1+1.1*e+1.25*d)*x ≤ f + d/2 := by
  have hu : x ≤ 0.4 := by linarith only [hf,hm,mul_nonneg he hx]
  linarith only [hf,mul_le_mul_of_nonneg_left hu hd]

def charge3 (r : Row) (t : Quote) (z : OpeningGroup) (h : Bool) :=
  norm t.r*(1+val (atTriple h z r t))

theorem mid_reflect (G : GRH) (hr : r ∈ S08.rows) (p : Notes true r z t)
    (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      charge3 r t z true + 1/10^9 := by
  obtain ⟨_,_,hm,hw,_⟩ := middle_ok p
  have hgap := p.gap
  rw [Nat.mul_comm 2 r.hi] at hgap
  apply (S08.reflected (z:=z) (j:=t.j) (m:=degree) (R:=t.j) G hr p.valid p.cert p.grid
    p.product le_rfl p.fits p.last p.refl p.time p.hi hgap hw hm hn ha hb).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (surcharge_bound G p)
    (add_nonneg zero_le_one (val_nonneg _))) le_rfl

theorem early_reflect (G : GRH) (hr : r ∈ S67.rows) (p : Notes false r z t)
    (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      charge3 r t z false + Middle.rebate N (r.iz/128) (r.iy/128) / 2 + 1/10^9 := by
  obtain ⟨_,hm,hw,_⟩ := earlier_ok p
  have hgap := p.gap
  rw [Nat.mul_comm 2 r.hi] at hgap
  apply (S67.reflected (z:=z) (j:=t.j) (m:=degree) (R:=t.j) G hr p.valid p.cert p.grid
    p.product le_rfl p.fits p.last p.refl p.time p.hi hgap hw hm hn ha hb).trans
  apply add_le_add _ le_rfl
  let A := 1+val (atTriple false z r t)
  let x := coefficient r t 1*A
  have hA : 0 ≤ A := add_nonneg zero_le_one (val_nonneg _)
  have hx : 0 ≤ x := by
    have hw : 0 ≤ v (P ((t.j:ℝ)/32) ++ seven) := by
      have hk : 4 ≤ (t.j:ℝ)/32 := by
        have hh : (624:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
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

#print axioms early_reflect
#print axioms mid_reflect
end SignedReflection.Reciprocal.Lower
