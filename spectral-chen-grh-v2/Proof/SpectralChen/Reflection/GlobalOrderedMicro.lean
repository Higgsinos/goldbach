import SpectralChen.Reflection.GlobalOrderedMicroPower
import SpectralChen.Reflection.GlobalOrderedMicroWindow
import SpectralChen.Reflection.GlobalOrderedLowerPacket

/-! Quantitative T5 on the actual short-packet long sums. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real SmoothingLimit SignedReflection.Targets SpectralChen.Intervals.Fourier

variable (c : Cell) {q N d i j : ℕ} {D M α β L J B₁ : ℝ}

theorem weighted_micro_error (g : GRH) (hu : 7.18 ≤ c.lo) (h : c.Y ≤ c.U) (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16)
    (hv : c.hi ≤ 1.7*c.lo) (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ (Shell.M i j:ℝ)/10^9/2 + 0.182 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo Cell.hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,Cell.hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported_fine hl h χ τ n)).trans ?_)
  exact Micro.power_cost_fine g (by linarith) hi hj hi' hj'

theorem micro_T5 (g : GRH) (hh : c.h = 1/16) (hu : 7.18 ≤ c.lo) (h : c.Y ≤ c.U)
    (hi : 80 ≤ i) (hj : i ≤ j)
    (hi' : (i:ℝ)/16 ≤ c.lo) (hj' : c.hi ≤ (j:ℝ)/16) (hv : c.hi ≤ 1.7*c.lo) (hp : Micro.Price c.lo c.hi M α β L)
    (hj₀ : (α+β)/2 ≤ J) (hb : 0.606*α + 0.21*β + 0.2445 + (Shell.M i j:ℝ)/10^9/2 ≤ B₁) (d : ℕ) : c.T5 d J B₁ := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have hf₀ := Nat.pos_of_mem_divisors hf
  have : NeZero f := ⟨hf₀.ne'⟩
  have hw := Micro.window hu (show c.Y-c.lo = 1/16 by unfold lo; linarith) h
    (show c.hi-c.U = 1/16 by unfold Cell.hi; linarith) (by linarith) hp τ hf' (χ := χ) g.complete
    (mem_filter.mp hχ).2
  have he := c.weighted_micro_error g hu h hi hj hi' hj' hv χ τ
  rw [norm_sub_rev] at he
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hf₀ : (1:ℝ) ≤ f) (by linarith [abs_nonneg τ] : 1 ≤ 4+|τ|))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hw).trans
    (by linarith only [hb,mul_le_mul_of_nonneg_right hj₀ hlog]))

end SpectralChen.Intervals.Rows.Ordered.Cell
