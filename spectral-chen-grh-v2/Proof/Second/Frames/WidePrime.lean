import Second.Frames.WideLong

open scoped BigOperators Classical
open Finset Real MeasureTheory SmoothingLimit
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier

variable (c : Cell) {q : ℕ} [NeZero q]
theorem weighted_difference_wide (hu : 0 < c.lo) (h : c.Y ≤ c.U) (hv : c.hi / c.lo ≤ 2.01)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 17 := by
  have hh : 0 < c.hi := by unfold lo at hu; unfold hi; linarith [c.hpos]
  let m := ⌊exp c.hi⌋₊
  have hm : 0 < m := Nat.le_floor (by simpa using one_le_exp_iff.mpr hh.le)
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_error hu h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hu]
  have hl := log_le_log (Nat.cast_pos.mpr hm) (Nat.floor_le (exp_pos c.hi).le)
  rw [log_exp] at hl
  change (∑ i ∈ range (m+1), Powers.error i) ≤ 17*c.lo
  linarith only [Powers.sum_error m hm,hl,(div_le_iff₀ hu).mp hv,hu]

theorem tail_T5_wide (grh : smoothlimit_grh) (hh : c.h = 1) (hu : 765 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : 3/2 ≤ c.hi/c.lo) (hv' : c.hi/c.lo ≤ 2.01) (d : ℕ) :
    c.T5 d 1 32 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Second.Frames.WideLong.window hu (show c.Y-c.lo = 1 by unfold lo; linarith) h
    (show c.hi-c.U = 1 by unfold hi; linarith) hv hv' τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := weighted_difference_wide c (by linarith) h hv' χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))


end
end Second.Frames

