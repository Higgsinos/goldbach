import Chen.Intervals.S45.S45Check
import SpectralChen.Prime.GlobalMarkExact

noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset SpectralChen.Resolvent.Finite.Corrections SignedReflection.Targets
open SignedReflection.Reciprocal.Clock
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
variable {N : ℕ} {Z Y U X D V₀ b : ℝ}

theorem v_le_V_low {r : ℝ} (hr : 4 ≤ r) (N : ℕ) : v (P r ++ seven) ≤ V N (exp r) := by
  rw [v_eq_W,W,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mpr ⟨h₁,h₂,
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
        (Nat.floor_le (exp_pos _).le)⟩)
  · intro p hp
    have h := ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_nonneg.mpr (g_pos h).2.le
  · intro p hp _
    have h := ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_le_self _ (g_pos h).1.le


structure Shape (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 42 ≤ log N
  high : log N ≤ 56
  zmin : 4 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  mass : 6 ≤ log N * v (P Z ++ seven)

namespace Shape
variable (h : Shape N Z Y)
include h

theorem unit : 6 ≤ log N * V N (exp Z) :=
  h.mass.trans (mul_le_mul_of_nonneg_left (v_le_V_low h.zmin N)
    (log_natCast_nonneg N))

theorem endpoint :
    √N*log N ≤ 0.000004 * B .first N (exp Z) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hl := h.low
  have hL : 0 < log N := by linarith
  have hs : 1000000000 ≤ √N := by
    have ht := log_bound (a:=21) (b:=1) (x:=1000000000)
      (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hs' : (log N)^2 ≤ 56^2 := pow_le_pow_left₀ hL.le h.high _
  have hc : log N ≤ 0.000004 * √N * V N (exp Z) / 6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h.unit (sqrt_nonneg N),hs,hs']
  have hb := mul_le_mul_of_nonneg_left hc (sqrt_nonneg N)
  rw [show √N * (0.000004 * √N * V N (exp Z) / 6) =
      0.000004 * ((√N * √N) * V N (exp Z) / 6) by ring,
      mul_self_sqrt hn.le] at hb
  exact hb

theorem sizes :
    53 ≤ exp Z ∧ exp Z ≤ exp (Y/2) ∧ exp (Y/2) ≤ exp Y ∧ exp Y ≤ N ∧
      (exp Y + 1)*(exp Z + 1) ≤ 4*√N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hz := h.zmin
  have h₁ : 53 ≤ exp Z := by
    have h₀ := log_bound (a:=4) (b:=1) (x:=53) (by decide) (by decide) (by decide +kernel)
    norm_num at h₀
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<53)).mp (by linarith)
  have h₂ : exp Z ≤ exp (Y/2) := exp_le_exp.mpr (by linarith only [h.zmax,h.ymin,h.low])
  have h₃ : exp (Y/2) ≤ exp Y := exp_le_exp.mpr (by linarith only [h.ymin,h.low])
  have h₄ : exp Y ≤ N := (exp_le_exp.mpr
    (show Y ≤ log N by linarith only [h.sum,h.low,hz])).trans_eq (exp_log hn)
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have hh : exp Y * exp Z ≤ √N := by
    rw [←exp_add,←log_le_log_iff (by positivity) (by positivity),log_exp,log_sqrt hn.le]
    exact h.sum
  have hv := mul_le_mul (show exp Y+1 ≤ 2*exp Y by linarith)
    (show exp Z+1 ≤ 2*exp Z by linarith) (by positivity) (by positivity)
  linarith only [hv,hh]

theorem unmarked
    (hd : B .first N (exp Z) * (1-D) ≤ starred N (exp Z) 1) :
    B .first N (exp Z) * (1-D-0.00002) ≤ S .first N (exp Z) 1 := by
  have hn : 0 < N := by have := h.hn; omega
  have hu := unmarked_le_row hn h.sizes.1
  have h₁ : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hf : (⌊√N⌋₊ : ℝ)+2 ≤ 4 * √N := by
    linarith only [h₁,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hf (log_natCast_nonneg N)
  linarith only [hu,ht,h.endpoint,hd,B_pos h.hn .first (exp Z)]



end Shape
#print axioms Shape.unmarked
end SignedReflection.Reciprocal.Tiny
