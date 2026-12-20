import SpectralChen.Reflection.GlobalOrderedMicroKernel
import SpectralChen.Reflection.GlobalOrderedMicroMass
import SpectralChen.Reflection.GlobalOrderedMicroTrivial

/-! Price parameters for the finite S03 windows. All numerical
inequalities are ordinary real inequalities, with just one logarithm. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Micro
open Real SmoothingLimit
open Shift (density density_sum K)

structure Price (u v M α β L : ℝ) : Prop where
  ratio : log (v/u) ≤ M
  low : 0.455 ≤ M
  alpha : 1.33*M+1.66*(2/u)^2 ≤ α
  beta : 0 ≤ β
  shape : ∃ R c, Shape L R (2/u) α c β

variable {M α β L : ℝ}

theorem Price.nonneg {u v : ℝ} (h : Price u v M α β L) : 0 ≤ α := by
  linarith only [h.low,h.alpha,sq_nonneg (2/u)]

theorem window_domination {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (h : Price u v M α β L) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      α*K 1.33 τ ρ + β*K L τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have hb : 2/u ≤ 0.279 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/16)+2/(1/16))/u+5/u^2 ≤ 32.36*(2/u) := by
    field_simp
    linarith
  obtain ⟨R,c,sh⟩ := h.shape
  simpa only [K,sq_abs] using domination (abs_nonneg _) h.low (by positivity)
    hb h.alpha h.beta sh (h₀.trans h.ratio) h₁ (h₂.trans hc)

theorem critical {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.606*α+0.21*β := by
  classical
  have hα := h.nonneg
  obtain ⟨R,c,sh⟩ := h.shape
  obtain ⟨hl,hl',_,_⟩ := sh.bounds (by exact div_nonneg (by norm_num) (by linarith)) h.beta
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<1.33) τ).mul_left α
  have h₂ := (density_sum hp (by linarith : 0<L) τ).mul_left β
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      α*density χ 1.33 τ z + β*density χ L τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm α,
      mul_left_comm β,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (window_domination hu hA hAB hB h τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact mass_pair hq hp grh τ hα h.beta hl hl'

theorem window {u A B v : ℝ} (hu : 7.18 ≤ u) (hA : A-u = 1/16)
    (hAB : A ≤ B) (hB : v-B = 1/16) (hv : v ≤ 1.7*u) (h : Price u v M α β L) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      (α+β)/2*log ((q:ℝ)*(4+|τ|)) + 0.606*α+0.21*β+0.0625 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Micro.trivial_bound (by linarith : 7 ≤ u) huA hAB hBv (by linarith) τ χ)
    (critical hu hA hAB hB hv h τ hq grh hp)).trans_eq (by ring)

end SpectralChen.Intervals.Rows.Ordered.Micro
