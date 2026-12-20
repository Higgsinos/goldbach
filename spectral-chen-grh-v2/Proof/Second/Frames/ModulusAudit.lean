import Second.Frames.MiddleExactAll0
import Second.Frames.MiddleExactAll1
import Second.Frames.MiddleTailAll
import Second.Early.ShortBesselData

/-! The actual reflected cutoffs satisfy the square-root modulus bound
at every real logarithmic point in each of their certified cells. -/
namespace Second.Frames.ModulusAudit

open Real Classical SpectralChen.Resolvent.Finite
noncomputable section

/-- An integer certificate for the logarithmic cutoff. -/
def cutoffOK (lo U : ℕ) : Prop :=
  15*U^2*10^(lo/256) ≤ 27^(lo/256)

instance (lo U : ℕ) : Decidable (cutoffOK lo U) := by
  unfold cutoffOK
  infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem low_cutoffs :
    ExactMiddleRow.allLowRows.all (fun r => decide (cutoffOK r.lo r.U)) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem exact_cutoffs :
    ExactMiddleRow.allMidRows.all (fun r => decide (cutoffOK r.lo r.U)) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail_cutoffs :
    TailMiddleRow.allTailRows.all (fun r => decide (cutoffOK r.lo r.U)) = true := by
  decide +kernel

/-- Up to the integer rounding of the left endpoint, the elementary
lower bound `27/10 < e` converts the integer certificate to a real one. -/
theorem cutoff_real {N lo U : ℕ} (hN : 0 < N) (ha : (lo:ℝ)/128 ≤ log N)
    (h : cutoffOK lo U) :
    (15:ℝ)*(U:ℝ)^2 ≤ √N := by
  let k := lo/256
  have hk : (k:ℝ) ≤ (lo:ℝ)/256 := by
    apply (le_div_iff₀ (by norm_num : 0 < (256:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self lo 256
  have hpow : (15:ℝ)*(U:ℝ)^2*(10:ℝ)^k ≤ (27:ℝ)^k := by
    unfold cutoffOK at h
    exact_mod_cast h
  have hcut : (15:ℝ)*(U:ℝ)^2 ≤ (27/10:ℝ)^k := by
    have hp := (le_div_iff₀ (by positivity : 0<(10:ℝ)^k)).mpr hpow
    rwa [←div_pow] at hp
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (27/10:ℝ)^k := hcut
    _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp (k:ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ exp (log N/2) := exp_le_exp.mpr (by linarith only [hk,ha])
    _ = √N := by rw [←log_sqrt hn.le, exp_log (sqrt_pos.2 hn)]

theorem low_modulus_bound {N : ℕ} (hN : 0 < N) (r : ExactMiddleRow)
    (hr : r ∈ ExactMiddleRow.allLowRows) (ha : (r.lo:ℝ)/128 ≤ log N) :
    (15:ℝ)*(r.U:ℝ)^2 ≤ √N := by
  exact cutoff_real hN ha (of_decide_eq_true (List.all_eq_true.mp low_cutoffs r hr))

theorem exact_modulus_bound {N : ℕ} (hN : 0 < N) (r : ExactMiddleRow)
    (hr : r ∈ ExactMiddleRow.allMidRows) (ha : (r.lo:ℝ)/128 ≤ log N) :
    (15:ℝ)*(r.U:ℝ)^2 ≤ √N := by
  exact cutoff_real hN ha (of_decide_eq_true (List.all_eq_true.mp exact_cutoffs r hr))

theorem tail_modulus_bound {N : ℕ} (hN : 0 < N) (r : TailMiddleRow)
    (hr : r ∈ TailMiddleRow.allTailRows) (ha : (r.lo:ℝ)/128 ≤ log N) :
    (15:ℝ)*(r.U:ℝ)^2 ≤ √N := by
  exact cutoff_real hN ha (of_decide_eq_true (List.all_eq_true.mp tail_cutoffs r hr))

/-- The short-frame certificate pays even twice the full base modulus
times the squared physical cutoff. -/
theorem short_modulus_bound {N : ℕ} (hN : 0 < N) (r : Second.Early.ShortBesselRow)
    (hr : r.geometry) (ha : (r.lo:ℝ)/400 ≤ log N) :
    (1155:ℝ)*(r.U:ℝ)^2 ≤ √N := by
  obtain ⟨_,_,_,_,_,_,hUW,_,_,_,_,_,hgeo,_,_,_,_,_,_,_⟩ := hr
  have hU : (r.U:ℝ) ≤ r.W := by exact_mod_cast hUW
  have hp : (2310:ℝ)*(r.W:ℝ)^2*(prec:ℝ) ≤ lower r.lo 800 := by
    have hh : (2310:ℝ)*(r.W:ℝ)*r.W*(prec:ℝ) ≤ lower r.lo 800 := by
      exact_mod_cast hgeo
    simpa only [pow_two,mul_assoc] using hh
  have hbound : (2310:ℝ)*(r.W:ℝ)^2 ≤ exp ((r.lo:ℝ)/800) := by
    apply (mul_le_mul_iff_right₀ prec_pos).mp
    simpa only [mul_comm (prec:ℝ),Nat.cast_ofNat] using hp.trans (lower_le r.lo (b:=800) (by decide))
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (2310:ℝ)*(r.W:ℝ)^2 := by
      have hS := pow_le_pow_left₀ (by positivity : 0 ≤ (r.U:ℝ)) hU 2
      nlinarith only [hS,sq_nonneg (r.W:ℝ)]
    _ ≤ exp ((r.lo:ℝ)/800) := hbound
    _ ≤ exp (log N/2) := exp_le_exp.mpr (by linarith only [ha])
    _ = √N := by rw [←log_sqrt hn.le, exp_log (sqrt_pos.2 hn)]

/-- The complete modulus of the reflected three-prime base of the
earliest interval is within the square-root bound. -/
theorem fixed105_bound {N : ℕ} (hN : 0 < N) (hL : 14 ≤ log N) :
    (105:ℝ) ≤ √N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (2:ℝ)^7 := by norm_num
    _ ≤ (exp 1)^7 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ exp (log N/2) := exp_le_exp.mpr (by linarith only [hL])
    _ = √N := by rw [←log_sqrt hn.le, exp_log (sqrt_pos.2 hn)]

end
end Second.Frames.ModulusAudit

