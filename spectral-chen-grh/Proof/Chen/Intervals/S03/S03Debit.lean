import Chen.Intervals.S03.S03Reading

/-! A single budget controls the prime, the repeated mark and the
short end. Beyond the last small box only the square tail is charged. -/
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Row
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows (V B B_pos band outer debit)
open SpectralChen.Intervals.Rows.Quadratic (activeBand bound_active_card)
open SpectralChen.Resolvent.Finite.Corrections (inactive_square half_debit)
open SpectralChen.Resolvent.Finite.Middle (outside inner_price)
open Real Finset SignedReflection.Targets
set_option maxHeartbeats 2000000
variable {r : Row} {N : ℕ}
namespace Scene
variable (h : Scene r N)
include h

theorem square_sum (G : GRH) :
    (∑ q ∈ band N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2)) ≤
      B .first N (exp r.Z)*units r.twice + (exp r.T+1)*((exp r.Z+1)*(log N/4)) := by
  have he : ∑ q ∈ band N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) =
      ∑ q ∈ activeBand N (exp r.Z) (exp r.T), SpectralChen.Intervals.Rows.S .first N (exp r.Z) (q^2) := by
    unfold activeBand
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    split
    · rfl
    · exact inactive_square hq (by tauto)
  rw [he]
  apply le_trans (sum_le_sum (fun q hq => h.sq G hq))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (bound_active_card _ _ (exp_pos _).le)
    (mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg _) (by norm_num))))
  have hs : ∀ q ∈ activeBand N (exp r.Z) (exp r.T), q.Prime ∧
      exp ((r.i:ℝ)/64) < (q:ℝ) ∧ (q:ℝ) ≤ exp ((↑(min 832 r.j):ℝ)/64) := by
    intro q hq
    obtain ⟨hh,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hh
    rw [←Z_eq,←T_eq]
    exact ⟨hp,hl,hu⟩
  have hh := Fine.sq_total (X:=r.X) (k:=r.k) (R:=r.R) h.inside'.1 h.inside'.2 hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (B_pos h.hn .first (exp r.Z)).le)
  simp only [mul_sum,←mul_div_assoc]
  exact le_rfl

theorem lengths : r.Z ≤ r.T ∧ r.Y + r.Z ≤ log N / 2 ∧ 0 ≤ r.Z := by
  have hp : (50:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast h.pair
  refine ⟨?_,?_,by unfold Z; positivity⟩
  · rw [Z_eq,T_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.inside'.2) (by norm_num)
  · unfold Z Y;linarith only [hp,h.ha]

theorem endpoints :
    (√N+56)*(log N/4) + (exp r.Y+1)*((exp r.Z+1)*(log N/4)) ≤
        B .first N (exp r.Z) * (val r.R * (36*val r.root)) := by
  have h0 : 0 < N := by have := h.hn;omega
  have hN : 0 < (N:ℝ) := by positivity
  have hL := log_natCast_nonneg N
  have hS : 0 < √N := by positivity
  have hs : 56 ≤ √N := by
    rw [←log_le_log_iff (by norm_num) hS,log_sqrt hN.le]
    have hu := pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith only [exp_one_gt_d9]) 6
    rw [←exp_nat_mul] at hu
    norm_num at hu
    have hh : log 56 ≤ 6 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    linarith only [hh,h.log_bounds.1]
  have hz := h.toConditions.expZ
  have hy := exp_le_exp.mpr (h.lengths.1.trans r.T_le)
  have hprod : exp r.Y * exp r.Z ≤ √N := by
    rw [←exp_add,←log_le_log_iff (by positivity) hS,log_exp,log_sqrt hN.le]
    exact h.lengths.2.1
  have hc : (exp r.Y+1)*(exp r.Z+1) ≤ 4*√N := by
    have ht := mul_le_mul (show exp r.Y + 1 ≤ 2*exp r.Y by linarith)
      (show exp r.Z+1 ≤ 2*exp r.Z by linarith) (by positivity) (by positivity)
    linarith only [ht,hprod]
  have hv : r.base ≤ V N (exp r.Z) := h.toConditions.rate _
  have hv' := h.toConditions.base_pos
  have hcoef : log N ≤ 4*V N (exp r.Z)*val r.R := by
    have h₁ := h.toConditions.price
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith only [h.hb,h₁,mul_le_mul_of_nonneg_left hv (val_nonneg r.R)]
  have hu := h.toConditions.root_price h.ha h0
  rw [div_le_iff₀ hS] at hu
  have hu' := mul_le_mul_of_nonneg_left hu hS.le
  rw [←mul_assoc, mul_comm (√N) (val _),mul_assoc,mul_self_sqrt hN.le,mul_one] at hu'
  have h_aux := mul_le_mul hcoef hu' hS.le (hL.trans hcoef)
  change _ ≤ ((N:ℝ)*V N (exp r.Z)/6) * _
  linarith only [h_aux,mul_le_mul_of_nonneg_right hs hL,mul_le_mul_of_nonneg_right hc hL]

theorem tail :
    1.5 * (r.hi/400) / r.base * (0.18 * exp (-r.T)) ≤ val r.R * (1.1*val r.tail) := by
  have hv := h.toConditions.base_pos
  have hh : 1.5 * (r.hi/400) / r.base ≤ 6*val r.R := by
    have he := h.toConditions.price
    rw [div_le_iff₀ (by positivity)] at he
    rw [div_le_iff₀ hv]
    linarith only [he]
  have hm := mul_le_mul hh (mul_le_mul_of_nonneg_left h.toConditions.tail_price
    (by norm_num : (0:ℝ) ≤ 0.18)) (by positivity) (mul_nonneg (by norm_num) (val_nonneg _))
  linarith only [hm,mul_nonneg (val_nonneg r.R) (val_nonneg r.tail)]

theorem cost_bound (G : GRH) :
    debit .first N (exp r.Z) (exp r.Y) + (√N+56)*(log N/4) ≤
    B .first N (exp r.Z)*((units r.full + units r.twice)/2 + r.expense) := by
  have hD := half_debit N (exp_le_exp.mpr h.lengths.1) (exp_le_exp.mpr r.T_le)
  have hpr := h.pr G
  have hsq := h.square_sum G
  have hT : r.T ≤ r.hi/400 := by
    linarith only [r.T_le,h.lengths.2.1,h.lengths.2.2,h.log_bounds.1,h.hb]
  have hf := inner_price G h.threshold rfl hT
  have hV := h.toConditions.rate N
  have h_aux := outside h.hn h.hb hf (by positivity) h.toConditions.base_pos hV
  have hcost := h_aux.trans (mul_le_mul_of_nonneg_left h.tail (B_pos h.hn _ _).le)
  have htail := mul_le_mul_of_nonneg_right (add_le_add (exp_le_exp.mpr r.T_le) (le_refl 1))
    (mul_nonneg (by positivity : 0 ≤ exp r.Z + 1) (div_nonneg (log_natCast_nonneg N)
      (by norm_num : (0:ℝ) ≤ 4)))
  unfold expense
  unfold T at hD hsq htail
  linarith only [h.endpoints,htail,hpr,hsq,hD,hcost]

end Scene
#print axioms Scene.cost_bound
end SignedReflection.Reciprocal.Micro.Row
