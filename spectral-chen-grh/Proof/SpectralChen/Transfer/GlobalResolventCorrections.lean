import SpectralChen.Transfer.GlobalResolventSquare
import SpectralChen.Transfer.GlobalResolventExpTable

/-! Scale estimates at every finite S09 input. For the square tail the
lower bound Y ≥ 0.32 log N is enough, including the first cell at 106. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset

variable {N : ℕ} {Z Y U X D : ℝ}

theorem growth {L : ℝ} (hL : 106 ≤ L) :
    (45.2*L)^2 ≤ exp (0.16*L) := by
  have hbase : 4800 ≤ exp 8.48 := by
    have hd : 4800*prec ≤ lower 848 100 := by decide +kernel
    have ht : 4800*(prec:ℝ) ≤ (lower 848 100:ℝ) := by exact_mod_cast hd
    have he := ht.trans (lower_le 848 (by decide : 0 < 100))
    apply le_of_mul_le_mul_right _ prec_pos
    rw [mul_comm (exp _)]
    exact he.trans_eq (by norm_num)
  have h : 45.2*L ≤ exp (0.08*L) := by
    rw [show 0.08*L = 8.48+(0.08*L-8.48) by ring,exp_add]
    apply le_trans _ (mul_le_mul hbase (add_one_le_exp (0.08*L-8.48))
      (by linarith) (exp_pos _).le)
    linarith
  exact (pow_le_pow_left₀ (by linarith) h 2).trans_eq (by
    rw [pow_two,←exp_add,show 0.08*L+0.08*L=0.16*L by ring])

structure Geometry (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 106 ≤ log N
  zmin : 9.875 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  density : 0.738 ≤ Z*V N (exp Z)

namespace Geometry
variable (h : Geometry N Z Y)
include h

theorem unit : 7.38 ≤ log N * V N (exp Z) := by
  have hh := mul_le_mul_of_nonneg_right h.zmax (V_pos N (exp Z)).le
  linarith only [h.density,hh]

theorem tail :
    (N:ℝ)*(log N/4)*(2/exp (Y/2)) ≤ 0.0002 * B .first N (exp Z) := by
  have h₁ := (growth h.low).trans (exp_le_exp.mpr (show 0.16*log N ≤ Y/2
    by linarith only [h.ymin]))
  have h₂ := mul_le_mul_of_nonneg_right h.unit (exp_pos (Y/2)).le
  have hL : 0 < log N := by linarith only [h.low]
  have h₃ : log N /2 ≤ 0.0002*V N (exp Z)*exp (Y/2)/6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [h₁,h₂,sq_nonneg (log N)]
  unfold B
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) N)]

theorem endpoint :
    √N*log N ≤ 0.00000001 * B .first N (exp Z) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hl := h.low
  have hL : 0 < log N := by linarith
  have hpow : (2:ℝ)^35 ≤ exp (0.34*log N) := by
    have h₂ : 2 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    apply (pow_le_pow_left₀ (by norm_num) h₂ 35).trans
    rw [←exp_nat_mul,exp_le_exp]
    norm_num
    linarith
  have hs : (45.2*log N)^2 * 2^35 ≤ √N := by
    apply (mul_le_mul (growth hl) hpow (by norm_num) (exp_pos _).le).trans
    rw [←exp_add,←log_le_log_iff (by positivity) (by positivity),log_exp,log_sqrt hn.le]
    linarith
  have hc : log N ≤ 0.00000001 * √N * V N (exp Z) / 6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h.unit (sqrt_nonneg N),hs,sq_nonneg (log N)]
  have hb := mul_le_mul_of_nonneg_left hc (sqrt_nonneg N)
  rw [show √N * (0.00000001 * √N * V N (exp Z) / 6) =
      0.00000001 * ((√N * √N) * V N (exp Z) / 6) by ring,
      mul_self_sqrt hn.le] at hb
  exact hb

theorem sizes :
    53 ≤ exp Z ∧ exp Z ≤ exp (Y/2) ∧ exp (Y/2) ≤ exp Y ∧ exp Y ≤ N ∧
      (exp Y + 1)*(exp Z + 1) ≤ 4*√N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hz := h.zmin
  have h₁ : 53 ≤ exp Z := by
    have hh := pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith only [exp_one_gt_d9]) 6
    rw [←exp_nat_mul] at hh
    exact le_trans (by norm_num) (hh.trans (exp_le_exp.mpr (by norm_num; linarith)))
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
    B .first N (exp Z) * (1-D-0.0000001) ≤ S .first N (exp Z) 1 := by
  have hn : 0 < N := by have := h.hn; omega
  have hu := unmarked_le_row hn h.sizes.1
  have h₁ : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hf : (⌊√N⌋₊ : ℝ)+2 ≤ 4 * √N := by
    linarith only [h₁,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hf (log_natCast_nonneg N)
  linarith only [hu,ht,h.endpoint,hd,B_pos h.hn .first (exp Z)]

theorem ordinary (hU : 0 ≤ U)
    (h1 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) ≤
      B .first N (exp Z) * X)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+U)/(q^2 : ℕ).totient) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) ≤
      B .first N (exp Z) * (X/2 + (1+U)*(2/exp Z) + 0.0002 + 0.0000001) := by
  obtain ⟨hz,hzu,huy,hyn,hc⟩ := h.sizes
  have hy := hzu.trans huy
  have hs := split_debit N hy hzu
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hsmall := small_squares h.hn (by linarith : 2 ≤ exp Z)
    (hy.trans hyn) (exp_pos _).le hU h2
  have hlarge := large_squares (by linarith : 2 ≤ exp (Y/2)) (huy.trans hyn) (exp Z)
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add huy (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  linarith only [hs,hm,hsmall,hlarge,hcard,hcard',h.endpoint,h.tail,h1,
    B_pos h.hn .first (exp Z)]

end Geometry
end SpectralChen.Resolvent.Finite.Corrections
#print axioms SpectralChen.Resolvent.Finite.Corrections.Geometry.unmarked
#print axioms SpectralChen.Resolvent.Finite.Corrections.Geometry.ordinary
#print axioms SpectralChen.Resolvent.Finite.Corrections.Geometry.tail
#print axioms SpectralChen.Resolvent.Finite.Corrections.Geometry.endpoint
