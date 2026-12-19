import SpectralChen.Reflection.GlobalOrderedKernel

/-! The real polynomial window has a Mellin transform dominated by the
same kernel as the original quadratic weight, with the exact scale √N. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Real MeasureTheory
variable (c : Cell) {N : ℕ}

private theorem minus {f g : ℝ → ℂ} {s a b : ℂ} (hf : HasMellin f s a)
    (hg : HasMellin g s b) (u : ℂ) :
    HasMellin (fun x => f x - u * g x) s (a - u * b) := by
  have h := hasMellin_const_smul hg.1 u
  simp only [smul_eq_mul,hg.2] at h
  have he := hasMellin_sub hf.1 h.1
  exact ⟨he.1,by rw [he.2,hf.2,h.2]⟩

theorem polynomial_value (τ : ℝ) : mellin (fun x => (c.W x:ℂ)) (line τ) =
    c.combination (fun j => rational j τ) := by
  have h (j : ℕ) : HasMellin (basis j) (line τ) (rational j τ) := basis_value j τ
  have hm := minus (minus (minus (minus (h 1) (h 2) (1/(c.b:ℂ))) (h 3)
    (1/(2*(c.b:ℂ)))) (h 4) (1/(3*(c.b:ℂ)))) (h 5) (1/(4*(c.b:ℂ)))
  refine Eq.trans ?_ hm.2
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · simp only [W,w,ite_eq_left (show 0 ≤ x ∧ x ≤ 1 from ⟨hx.1.le,hx.2⟩),
      correction,basis,mode,Set.indicator_of_mem hx]
    push_cast
    ring
  have hw : w x = 0 := by
    unfold w
    split
    · rename_i h
      have he : x = 0 := le_antisymm (not_lt.mp (fun ht => hx ⟨ht,h.2⟩)) h.1
      rw [he,zero_mul]
    rfl
  simp [basis,mode,hx,W,hw]

theorem T8_kernel (hn : 0 < N) (τ : ℝ) :
    ‖c.transform N τ‖ ≤ √(N:ℝ) * (τ^2 + 15/4)⁻¹ := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : c.scaled N = fun x => (c.W ((N:ℝ)⁻¹*x):ℂ) := by
    funext x
    simp [scaled,div_eq_inv_mul]
  rw [transform,he,mellin_comp_mul_left (fun x => (c.W x:ℂ)) _ (inv_pos.mpr hn'),c.polynomial_value,smul_eq_mul,
    norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hn')]
  have hs : ((N:ℝ)⁻¹) ^ (-line τ).re = √(N:ℝ) := by
    rw [show (-line τ).re = -(1/2:ℝ) by simp [line],Real.inv_rpow hn'.le,
      Real.rpow_neg hn'.le,inv_inv,Real.sqrt_eq_rpow]
  rw [hs]
  exact mul_le_mul_of_nonneg_left ((c.convex τ).trans (first_decay τ)) (sqrt_nonneg _)

theorem kernel_energy (hn : 0 < N) {K : ℝ → ℝ} (hK : Continuous K)
    (hi : Integrable (fun τ => K τ ^ 2 * (τ^2 + 15/4)⁻¹)) :
    Integrable (fun τ => K τ ^ 2 * ‖c.transform N τ‖) ∧
    c.energy N K ≤ √(N:ℝ) * ((1 / (2*π)) * ∫ τ, K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
  have hl : Integrable (c.transform N) := by
    have h := (c.convergence hn).vertical
    unfold Complex.VerticalIntegrable at h
    unfold transform line
    convert h using 1
  have hu (τ : ℝ) :
      ‖K τ ^ 2 * ‖c.transform N τ‖‖ ≤ √(N:ℝ) * (K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c.T8_kernel hn τ) (sq_nonneg _)
  have ht := (hi.const_mul √(N:ℝ)).mono'
    ((hK.pow 2).aestronglyMeasurable.mul hl.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hu)
  refine ⟨ht,?_⟩
  have hb := integral_mono ht (hi.const_mul √(N:ℝ)) (fun τ => (le_abs_self _).trans (hu τ))
  rw [integral_const_mul] at hb
  rw [energy,mul_left_comm √(N:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end SpectralChen.Intervals.Rows.Ordered.Cell
