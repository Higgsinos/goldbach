import SpectralChen.Reflection.GlobalOrderedPrime
import SpectralChen.Reflection.GlobalOrderedHeight
import SpectralChen.Reflection.GlobalOrderedDualKernel
import SpectralChen.Reflection.GlobalOrderedTrivialCost
import Chen.Estimates.Common.ReciprocalPowers

/-! The finite-window T5 with constants (0.5,0.60), including prime powers. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier

namespace Shift

theorem critical_finite {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.5*log ((q:ℝ)*(4+|τ|)) + 0.04 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<3/2) τ).mul_left 0.9
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<128) τ).mul_left 0.1
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.9*density χ (3/2) τ z + 0.1*density χ 128 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm (0.9:ℝ),
      mul_left_comm (0.1:ℝ),← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ

theorem finite_window {u A B v : ℝ} (hu : 35.8 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.81*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.5*log ((q:ℝ)*(4+|τ|)) + 0.041 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (trivial_bound hu huA hAB hBv hv τ χ)
    (critical_finite hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)

end Shift

namespace Cell
variable (c : Cell) {q : ℕ}

theorem weighted_supported (hu : 0 < c.lo) (h : c.Y ≤ c.U) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) :
    ‖c.weighted χ τ n -
      (if n.Prime ∧ c.lo < log n ∧ log n < c.hi then c.smooth τ n * χ n else 0)‖ ≤
      (if c.lo < log n then Powers.error n else 0) / c.lo := by
  by_cases he : c.lo < log n
  · rw [ite_eq_left he]
    exact c.weighted_error hu h χ τ n
  rw [ite_eq_right (fun hf => he hf.2.1),ite_eq_right he]
  rcases eq_or_ne n 0 with rfl|hn
  · simp [weighted,smoothlimit_gm_coefficient]
  rw [c.weighted_eq h χ τ (Nat.pos_of_ne_zero hn),c.zero_of_outside (fun hf => he hf.1)]
  simp

theorem weighted_finite_error (hu : 35.8 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.53 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  exact SignedReflection.Reciprocal.power_cost hu hh hv

theorem finite_T5 (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 35.8 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.81*c.lo) (d : ℕ) :
    c.T5 d 0.5 0.60 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.finite_window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.weighted_finite_error hu h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))

end Cell
end SpectralChen.Intervals.Rows.Ordered
