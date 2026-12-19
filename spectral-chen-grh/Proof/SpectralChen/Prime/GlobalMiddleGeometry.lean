import SpectralChen.Prime.GlobalMiddleSquare
import SpectralChen.Prime.GlobalMiddleTransfer

/-! Uniform endpoint and square costs before the final row comparison. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset Corrections SignedReflection.Targets
open SignedReflection.Reciprocal.Clock (P)
variable {N : ℕ} {Z Y U X D V₀ b : ℝ}

structure Shape (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 56 ≤ log N
  high : log N ≤ 106
  zmin : 4.875 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  mass : 6 ≤ log N * v (P Z ++ seven)

namespace Shape
variable (h : Shape N Z Y)
include h

theorem unit : 6 ≤ log N * V N (exp Z) :=
  h.mass.trans (mul_le_mul_of_nonneg_left (Ordered.Grid.v_le_V_base h.zmin N)
    (log_natCast_nonneg N))

theorem endpoint :
    √N*log N ≤ 0.00000001 * B .first N (exp Z) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hl := h.low
  have hL : 0 < log N := by linarith
  have hs : 1200000000000 ≤ √N := by
    have ht := log_bound (a:=28) (b:=1) (x:=1200000000000)
      (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hs' : (log N)^2 ≤ 106^2 := pow_le_pow_left₀ hL.le h.high _
  have hc : log N ≤ 0.00000001 * √N * V N (exp Z) / 6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h.unit (sqrt_nonneg N),hs,hs']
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
    have h₀ := log_bound (a:=39) (b:=8) (x:=53) (by decide) (by decide) (by decide +kernel)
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
    B .first N (exp Z) * (1-D-0.0000001) ≤ S .first N (exp Z) 1 := by
  have hn : 0 < N := by have := h.hn; omega
  have hu := unmarked_le_row hn h.sizes.1
  have h₁ : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hf : (⌊√N⌋₊ : ℝ)+2 ≤ 4 * √N := by
    linarith only [h₁,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hf (log_natCast_nonneg N)
  linarith only [hu,ht,h.endpoint,hd,B_pos h.hn .first (exp Z)]


theorem ordinary (g : GRH) {i : ℕ} (hi : 200 ≤ i) (he : Z = (i:ℝ)/32)
    (hb : log N ≤ b) (hv : 0 < V₀) (hv' : V₀ ≤ V N (exp Z))
    (hy : 11 ≤ Y/2) (hU : 0 ≤ U)
    (h1 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) ≤
      B .first N (exp Z) * X)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+U)/(q^2 : ℕ).totient) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) ≤
      B .first N (exp Z) * (X/2 + (1+U)*(0.18*exp (-Z)) +
        1.5*b/V₀*(0.1*exp (-(Y/2))) + 0.0000001) := by
  obtain ⟨hz,hzu,huy,hyn,hc⟩ := h.sizes
  have hyz := hzu.trans huy
  have hs := split_debit N hyz hzu
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hsmall := inner_squares h.hn hb (inner_price g hi he
    (by linarith only [h.zmax,h.low,hb])) hU h2
  have ht : SquareTail (b:=b) (Y/2) (0.1*exp (-(Y/2))) :=
    outer_charge g hy (by linarith only [h.sum,h.zmin,hb,h.low])
  have hlarge := outside h.hn hb ht (by positivity) hv hv'
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add huy (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  linarith only [hs,hm,hsmall,hlarge,hcard,hcard',h.endpoint,h1,
    B_pos h.hn .first (exp Z)]

end Shape
end SpectralChen.Resolvent.Finite.Middle
#print axioms SpectralChen.Resolvent.Finite.Middle.Shape.ordinary
#print axioms SpectralChen.Resolvent.Finite.Middle.Shape.unmarked
