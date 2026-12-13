import SpectralChen.IsometrySymmetry
import SpectralChen.Regularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Square integrability of the four actual profiles

All sample functions include the square root of the weight of the residual
singleton. Their products are therefore integrated against the unweighted law.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape
open Wave

def wave (F : List ℝ → ℝ) (w : Sample) :=
  F (lengths w.1 w.2 1) / Real.sqrt (residual w.1 w.2 1)

theorem wave_product (F G : List ℝ → ℝ) :
    (fun w => wave F w * wave G w) = liftShape 1 (fun l => F l * G l) := by
  ext w
  rw [wave, wave, div_mul_div_comm, ← sq, Real.sq_sqrt (residual_nonneg zero_lt_one w),
    liftShape, div_eq_mul_inv, mul_comm]

theorem wave_X (t d : ℝ) (ht : 0 ≤ t) (w : Sample) :
    wave (fun l => X l t / Real.sqrt d) w =
      observe 1 w (stepClass 1 t) / Real.sqrt d := by
  rw [step_observation zero_lt_one ht, wave]
  ring

theorem divisor {f : Sample → ℝ} (hf : MemLp f 2 law) (u : ℝ) :
    MemLp (fun w => f w / u) 2 law := by
  simpa only [div_eq_inv_mul] using hf.const_mul u⁻¹

theorem mem_A : MemLp (wave A) 2 law := by
  unfold A
  exact (divisor (observation_mem zero_lt_one (stepClass 1 a)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X a a a_pos.le w).symm)

theorem mem_B : MemLp (wave B) 2 law := by
  unfold B
  exact (divisor (observation_mem zero_lt_one (stepClass 1 b)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b a b_pos.le w).symm)

theorem mem_U : MemLp (wave U) 2 law := by
  unfold U
  exact (divisor (observation_mem zero_lt_one (stepClass 1 c)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (wave_X c c c_pos.le w).symm)

theorem norm_X {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) :
    (∫ w, wave (fun l => X l t / Real.sqrt d) w ^ 2 ∂law) = t / d := by
  simp only [wave_X t d ht, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simp only [sq, step_gram zero_lt_one ht ht, min_eq_right ht', min_self]

theorem norm_B : (∫ w, wave B w ^ 2 ∂law) = b/a :=
  norm_X b_pos.le (b_le.trans (by norm_num)) a_pos

theorem norm_A : (∫ w, wave A w ^ 2 ∂law) = 1 := by
  unfold A
  rw [norm_X a_pos.le (by norm_num [a]) a_pos, div_self a_pos.ne']

theorem norm_U : (∫ w, wave U w ^ 2 ∂law) = 1 := by
  unfold U
  rw [norm_X c_pos.le (by norm_num [c]) c_pos, div_self c_pos.ne']

theorem norm_AB : (∫ w, wave A w * wave B w ∂law) = 1 := by
  unfold A B
  simp only [wave_X a a a_pos.le, wave_X b a b_pos.le, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le]
  rw [integral_div, step_gram zero_lt_one a_pos.le b_pos.le, min_eq_right (show a ≤ 1 by norm_num [a]),
    min_eq_left (by norm_num [a,b,gap]), div_self a_pos.ne']

/-- The numerator of V as a function of the profile coordinate. -/
def longProfileAt (e t : ℝ) :=
  (Iic e).indicator (fun t => alpha - beta*t) t - j * step c t

theorem mem_long (e : ℝ) : MemLp (longProfileAt e) 2 (seg 1) := by
  have hm : MemLp (fun t => alpha - beta*t) 2 (seg 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    exact (show Continuous (fun t : ℝ => (alpha - beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact (hm.indicator measurableSet_Iic.nullMeasurableSet).sub
    ((step_mem 1 c).const_mul j)

private theorem affine_integral {u p q : ℝ} (hu : 0 ≤ u) :
    (∫ t, p - q*t ∂seg u) = p*u - q*u^2/2 := by
  rw [seg, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun t => q*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

def longRampAt (e u : ℝ) := (alpha-beta*e) * ramp (u+e) + beta/2 * ramp (u+e)^2 - j * ramp (u+c)

theorem primitive_long {e : ℝ} (he : 0 < e) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪stepClass 1 t, (mem_long e).toLp _⟫ = -longRampAt e (-t) + (alpha*e-beta*e^2/2-j*c) := by
  rw [step_inner, min_eq_right ht.2]
  have hi : Integrable (fun u => alpha - beta*u) (seg t) :=
    (show Continuous (fun u : ℝ => alpha - beta*u) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := ((step_mem t c).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul j
  unfold longProfileAt
  rw [integral_sub (hi.indicator measurableSet_Iic) hj, integral_const_mul, step, seg,
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc]
  change (∫ u, alpha-beta*u ∂seg (min t e)) - j * (max (min t c - 0) 0 • (1:ℝ)) = _
  rw [affine_integral (le_min ht.1 he.le), sub_zero, max_eq_left (le_min ht.1 c_pos.le),
    smul_eq_mul, mul_one]
  have hr (u : ℝ) : ramp (-t+u) = u - min t u := by
    simp only [ramp, min_def, max_def]
    split_ifs <;> linarith
  rw [longRampAt, hr, hr]
  ring

def numeratorAt (e : ℝ) (l : List ℝ) :=
  (alpha-beta*e)*X l e + beta/2*Y l e - j*X l c

def columnAt (e : ℝ) (l : List ℝ) := numeratorAt e l / Real.sqrt c

theorem wave_long {e : ℝ} (he₀ : 0 < e) (w : Sample) :
    wave (numeratorAt e) w = observe 1 w ((mem_long e).toLp _) := by
  rw [observe_apply]
  have he : stopped w.1 w.2 1 (fun t => ⟪stepClass 1 t, (mem_long e).toLp _⟫) =
      stopped w.1 w.2 1 (fun t => -longRampAt e (0-t)) := by
    apply stopped_congr _ _ zero_le_one (c := alpha*e-beta*e^2/2-j*c)
    intro t ht
    rw [zero_sub, primitive_long he₀ t ht]
  rw [he, stopped_difference, wave]
  have hd (φ ψ : ℝ → ℝ) (l : List ℝ) :
      diff (fun u => φ u - ψ u) l 0 = diff φ l 0 - diff ψ l 0 := by
    simp_rw [show (fun u => φ u - ψ u) = fun u => φ u + (-1)*ψ u by ext; ring,
      diff_add, diff_smul]
    ring
  unfold longRampAt
  simp only [hd, diff_add, diff_smul, numeratorAt, X, Y]
  rw [diff_shift ramp, diff_shift ramp, diff_shift (fun t => ramp t ^ 2)]
  simp

theorem column_observation {e : ℝ} (he : 0 < e) (w : Sample) :
    wave (columnAt e) w = observe 1 w ((mem_long e).toLp _) / Real.sqrt c := by
  rw [← wave_long he]
  unfold wave columnAt
  ring

theorem mem_column {e : ℝ} (he : 0 < e) : MemLp (wave (columnAt e)) 2 law :=
  (divisor (observation_mem zero_lt_one ((mem_long e).toLp _)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (column_observation he w).symm)

theorem mem_V : MemLp (wave V) 2 law := mem_column (c_pos.trans_le c_le_e)

def longProfile := longProfileAt e
def longRamp := longRampAt e

def normAt (e : ℝ) := (alpha^2*e - alpha*beta*e^2 + beta^2*e^3/3 -
  2*j*alpha*c + j*beta*c^2 + j^2*c) / c

private theorem integral_quad {e : ℝ} (he : 0 ≤ e) :
    (∫ t, (alpha-beta*t)^2 ∂seg e) = alpha^2*e-alpha*beta*e^2+beta^2*e^3/3 := by
  have hi (f : ℝ → ℝ) (h : Continuous f) : Integrable f (seg e) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) : (alpha-beta*x)^2 = (alpha^2 - (2*alpha*beta)*x) + beta^2*x^2 := by ring
  simp_rw [hp]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), affine_integral he,
    integral_const_mul, seg, ← intervalIntegral.integral_of_le he, integral_pow]
  norm_num
  ring

theorem norm_column {e : ℝ} (hc : c ≤ e) (he : e ≤ 1) :
    (∫ w, wave (columnAt e) w ^ 2 ∂law) = normAt e := by
  simp_rw [column_observation (c_pos.trans_le hc), div_pow, Real.sq_sqrt c_pos.le]
  rw [integral_div]
  have h := gram zero_lt_one (mem_long e) (mem_long e)
  simp only [← sq] at h
  rw [h, normAt]
  congr 1
  let P := fun t : ℝ => (alpha-beta*t)^2
  let Q := fun t : ℝ => (j^2-2*j*alpha) - (-2*j*beta)*t
  have hsplit (t : ℝ) : longProfileAt e t ^ 2 =
      (Iic e).indicator P t + (Iic c).indicator Q t := by
    by_cases ht : t ≤ c
    · simp [longProfileAt, step, P, Q, ht, ht.trans hc]; ring
    · by_cases ht' : t ≤ e <;> simp [longProfileAt, step, P, Q, ht, ht']
  have hp : Integrable P (seg 1) := (show Continuous P by unfold P; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hq : Integrable Q (seg 1) := (show Continuous Q by unfold Q; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  simp_rw [hsplit]
  rw [integral_add (hp.indicator measurableSet_Iic) (hq.indicator measurableSet_Iic),
    seg, setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, inf_eq_right.mpr he,
    inf_eq_right.mpr (show c ≤ 1 by norm_num [c])]
  change (∫ t, (alpha-beta*t)^2 ∂seg e) +
    (∫ t, (j^2-2*j*alpha) - (-2*j*beta)*t ∂seg c) = _
  rw [integral_quad (c_pos.le.trans hc), affine_integral c_pos.le]
  ring

def K := normAt e

theorem norm_V : (∫ w, wave V w ^ 2 ∂law) = K :=
  norm_column c_le_e (by norm_num [e,gap])

theorem norm_UV : (∫ w, wave U w * wave V w ∂law) = 1 := by
  change (∫ w, wave U w * wave (columnAt e) w ∂law) = 1
  unfold U
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, wave_X c c c_pos.le, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]
  rw [integral_div, isometry zero_lt_one, primitive_long he c ⟨c_pos.le, by norm_num [c]⟩]
  norm_num [longRampAt, ramp, alpha, beta, e, gap, c, j]

end SpectralChen.Shape
