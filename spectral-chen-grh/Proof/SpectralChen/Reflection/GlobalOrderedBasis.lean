import SpectralChen.Reflection.GlobalOrderedProjection

/-! Each x^j(1−x) on the unit interval has two powers of vertical decay.
The cancellation is taken before the absolute value. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open MeasureTheory

def mode (j : ℕ) := (Set.Ioc (0:ℝ) 1).indicator (fun x => (x:ℂ) ^ j)
def basis (j : ℕ) := fun x => mode j x - mode (j+1) x
def shift (j : ℕ) (τ : ℝ) := line τ + (j:ℂ)

theorem mode_value (j : ℕ) (τ : ℝ) :
    HasMellin (mode j) (line τ) (1 / shift j τ) := by
  simpa only [mode,shift,Complex.cpow_natCast] using
    hasMellin_cpow_Ioc (j:ℂ) (s := line τ) (by norm_num [line]; positivity)

theorem shift_sq (j : ℕ) (τ : ℝ) :
    ‖shift j τ‖^2 = (1/2+(j:ℝ))^2 + τ^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [shift,line,pow_two]

theorem shift_ne (j : ℕ) (τ : ℝ) : shift j τ ≠ 0 := by
  have hp : 0 < ‖shift j τ‖^2 := by rw [shift_sq]; positivity
  intro h
  simp [h] at hp

theorem shift_lower {j : ℕ} (hj : 1 ≤ j) (τ : ℝ) :
    Real.sqrt (1+τ^2) ≤ ‖shift j τ‖ := by
  rw [Real.sqrt_le_iff,shift_sq]
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨norm_nonneg _,by nlinarith⟩

theorem basis_value (j : ℕ) (τ : ℝ) :
    HasMellin (basis j) (line τ) ((shift j τ * shift (j+1) τ)⁻¹) := by
  have h := hasMellin_sub (mode_value j τ).1 (mode_value (j+1) τ).1
  refine ⟨h.1, h.2.trans ?_⟩
  rw [(mode_value j τ).2,(mode_value (j+1) τ).2]
  have h₀ := shift_ne j τ
  have h₁ := shift_ne (j+1) τ
  field_simp
  simp [shift]

structure Decay (f : ℝ → ℂ) : Prop where
  direct : ∀ τ, MellinConvergent f (line τ)
  vertical : Integrable (fun τ => mellin f (line τ))

theorem basis_decay {j : ℕ} (hj : 1 ≤ j) : Decay (basis j) := by
  refine ⟨fun τ => (basis_value j τ).1,?_⟩
  simp_rw [(basis_value j _).2]
  have hc : Continuous (fun τ => (shift j τ * shift (j+1) τ)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun τ => mul_ne_zero (shift_ne _ _) (shift_ne _ _))
    unfold shift line
    fun_prop
  refine integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_inv,norm_mul]
  refine inv_anti₀ (by positivity : 0 < 1+τ^2) ?_
  · rw [← Real.mul_self_sqrt (by positivity : 0 ≤ 1+τ^2)]
    exact mul_le_mul (shift_lower hj τ) (shift_lower (show 1 ≤ j+1 by omega) τ)
      (Real.sqrt_nonneg _) (norm_nonneg _)

variable {f g : ℝ → ℂ}

theorem Decay.sub (hf : Decay f) (hg : Decay g) : Decay (fun x => f x - g x) := by
  have h (τ : ℝ) := hasMellin_sub (hf.direct τ) (hg.direct τ)
  exact ⟨fun τ => (h τ).1,(hf.vertical.sub hg.vertical).congr
    (Filter.Eventually.of_forall fun τ => (h τ).2.symm)⟩

theorem Decay.mul (hf : Decay f) (a : ℂ) : Decay (fun x => a * f x) := by
  have h (τ : ℝ) := hasMellin_const_smul (hf.direct τ) a
  exact ⟨fun τ => (h τ).1,(hf.vertical.const_mul a).congr
    (Filter.Eventually.of_forall fun τ => (h τ).2.symm)⟩

theorem Decay.scale (hf : Decay f) {a : ℝ} (ha : 0 < a) :
    Decay (fun x => f (a*x)) := by
  refine ⟨fun τ => (MellinConvergent.comp_mul_left ha).mpr (hf.direct τ),?_⟩
  simp_rw [mellin_comp_mul_left f _ ha,smul_eq_mul]
  have hc : Continuous (fun τ => (a:ℂ) ^ (-line τ)) := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),line]
    fun_prop
  refine hf.vertical.bdd_mul hc.aestronglyMeasurable (c := a ^ (-(1/2:ℝ)))
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp [line]

end SpectralChen.Intervals.Rows.Ordered.Cell
