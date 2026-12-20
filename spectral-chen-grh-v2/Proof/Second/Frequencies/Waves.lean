import Second.Frequencies.Kernel
import Second.Frequencies.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Trigonometric coefficients from an interval discrepancy

The direction of projection is chosen after the sample has been
summed. This preserves the Euclidean norm in the estimate. -/
noncomputable section
namespace Second.Frequencies
open Real Finset

def wave (a b t : ℝ) : ℝ := a * cos t + b * sin t

theorem wave_abs (a b t : ℝ) :
    |wave a b t| ≤ √(a^2+b^2) := by
  have h : wave a b t ^ 2 + wave b (-a) t ^ 2 = a^2+b^2 := by
    unfold wave
    linarith only [congrArg (fun y : ℝ => (a^2+b^2)*y) (sin_sq_add_cos_sq t)]
  have h' : wave a b t ^ 2 ≤ (√(a^2+b^2))^2 := by
    rw [sq_sqrt (by positivity)]
    linarith only [h, sq_nonneg (wave b (-a) t)]
  exact (sq_le_sq.mp h').trans (le_of_eq (abs_of_nonneg (sqrt_nonneg _)))

theorem wave_deriv (a b k u : ℝ) :
    HasDerivAt (fun t => wave a b (k*t)) (k * wave b (-a) (k*u)) u := by
  have ht : HasDerivAt (fun x : ℝ => k*x) k u := by
    simpa using (hasDerivAt_id' u).const_mul k
  unfold wave
  convert (ht.cos.const_mul a).add (ht.sin.const_mul b) using 1
  ring

variable {ι : Type*} {R k E : ℝ} {P : Finset ι} {w x : ι → ℝ}

theorem projected_bound (a b : ℝ) (hR : 0 ≤ R) (hk : 0 < k)
    (hcos : cos (k*R) = 1)
    (hx : ∀ i ∈ P, x i ∈ Set.Icc 0 R)
    (he : ∀ u ∈ Set.Icc 0 R, |cumulative P w x u-u| ≤ E) :
    |∑ i ∈ P, w i * wave a b (k*x i)| ≤ E*(1+k*R)*√(a^2+b^2) := by
  have hs : sin (k*R) = 0 := by
    have h := sin_sq_add_cos_sq (k*R)
    rw [hcos] at h
    nlinarith
  let g := fun t => -wave b (-a) (k*t)/k
  have hg : ∀ t, HasDerivAt g (wave a b (k*t)) t := by
    intro t
    convert (wave_deriv b (-a) k t).neg.div_const k using 1
    unfold wave
    field_simp
    ring
  have hp : g R = g 0 := by simp [g,wave,hs,hcos]
  have hc : Continuous (fun t => k * wave b (-a) (k*t)) := by
    unfold wave
    fun_prop
  have hb : ∀ u, |k * wave b (-a) (k*u)| ≤ k * √(a^2+b^2) := by
    intro u
    rw [abs_mul,abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    simpa only [neg_sq,add_comm (b^2)] using wave_abs b (-a) (k*u)
  have h := abel_wave_bound hR hx hc (wave_deriv a b k) hg hp he
    (wave_abs a b (k*R)) hb
  convert h using 1
  ring

/-- Passing from a uniform estimate in every real direction to the
quadratic power of the complex coefficient. -/
theorem power_of_projections (P : Finset ι) (w x : ι → ℝ) (k e : ℝ)
    (he : ∀ a b, |∑ i ∈ P, w i * wave a b (k*x i)| ≤ e * √(a^2+b^2)) :
    power P w x k ≤ e^2 := by
  let a := ∑ i ∈ P, w i*cos (k*x i)
  let b := ∑ i ∈ P, w i*sin (k*x i)
  have h : (∑ i ∈ P, w i*wave a b (k*x i)) = a^2+b^2 := by
    calc
      _ = ∑ i ∈ P, (a*(w i*cos (k*x i))+b*(w i*sin (k*x i))) :=
        sum_congr rfl fun i _ => by unfold wave; ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; change a*a + b*b = _; ring
  have r := (le_abs_self _).trans (he a b)
  rw [h] at r
  change a^2+b^2 ≤ e^2
  have hnn : 0 ≤ a^2+b^2 := by positivity
  rcases hnn.eq_or_lt with h0|hpos
  · rw [← h0]
    exact sq_nonneg _
  · have hs := sqrt_pos.mpr hpos
    have hmul : √(a^2+b^2) * √(a^2+b^2) ≤ e * √(a^2+b^2) := by
      rw [← sq,sq_sqrt hnn]; exact r
    have hm := pow_le_pow_left₀ hs.le ((mul_le_mul_iff_left₀ hs).mp hmul) 2
    rwa [sq_sqrt hnn] at hm

theorem power_bound (hR : 0 ≤ R) (hk : 0 < k)
    (hcos : cos (k*R) = 1)
    (hx : ∀ i ∈ P, x i ∈ Set.Icc 0 R)
    (he : ∀ u ∈ Set.Icc 0 R, |cumulative P w x u-u| ≤ E) :
    power P w x k ≤ (E*(1+k*R))^2 :=
  power_of_projections P w x k _ (fun a b => projected_bound a b hR hk hcos hx he)

theorem projected_loss (P Q : Finset ι) (w x : ι → ℝ) (a b k E : ℝ)
    [DecidableEq ι] (hs : Q ⊆ P) (hw : ∀ i ∈ P, 0 ≤ w i)
    (he : ∑ i ∈ P \ Q, w i ≤ E) :
    |∑ i ∈ Q, w i * wave a b (k*x i)| ≤
        |∑ i ∈ P, w i * wave a b (k*x i)| + E*√(a^2+b^2) := by
  let f := fun i => w i * wave a b (k*x i)
  have eq := sum_sdiff hs (f := f)
  have h : (∑ i ∈ Q, f i) = (∑ i ∈ P, f i)-(∑ i ∈ P \ Q, f i) := by linarith
  change |∑ i ∈ Q, f i| ≤ |∑ i ∈ P, f i| + _
  rw [h]
  apply (abs_sub _ _).trans
  refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hh := hw i (mem_sdiff.mp hi).1
  rw [show f i = w i * wave a b (k*x i) from rfl,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (wave_abs _ _ _) hh

end Second.Frequencies

