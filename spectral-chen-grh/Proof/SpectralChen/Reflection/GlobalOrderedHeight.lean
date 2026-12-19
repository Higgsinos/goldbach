import SpectralChen.Reflection.GlobalOrderedLimit
import SpectralChen.Reflection.GlobalOrderedCorrection
import SpectralChen.Reflection.GlobalOrderedEuler

/-! A shifted, parity-uniform bound for the Poisson mass of critical zeros. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real SmoothingLimit Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem mass_bound (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh)
    {s : ℝ} (hs : 2 ≤ s) (t : ℝ) :
    mass χ (s-1/2) t ≤ (log q-log (2*π))/2 + log (s+2+|t|)/2 + ‖euler χ s t‖ := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (euler_limit χ t)
  have hm := (center_limit hp t).add he
  change Tendsto _ _ (𝓝 ((log q-log (2*π))/2 + (0:ℂ).re)) at hm
  rw [Complex.zero_re,add_zero] at hm
  apply ge_of_tendsto ((hm.add_const (log (s+2+|t|)/2)).add_const ‖euler χ s t‖)
  filter_upwards [eventually_ge_atTop s] with A hA
  have h := mass_difference hq hp grh (by linarith : 1<s) (by linarith : s ≤ A+2) t
  simp only [Function.comp_apply]
  linarith only [h,correction hq χ hs hA t,mass_compare hp (by linarith : 1≤A) t,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ s t))]

theorem log_pi : 1.82 ≤ log (2*π) := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^8/(2*π)^3)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have h₀ : 2^8/(2*π)^3 ≤ 1.04 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < (2*3.14)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d20] : (2:ℝ)*3.14 ≤ 2*π) 3)).trans
      (by norm_num)
  push_cast at h
  linarith [log_two_gt_d9]

theorem mass_pair (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    0.9*mass χ (3/2) t + 0.1*mass χ 128 t ≤ 0.5 * log ((q:ℝ)*(4+|t|)) + 0.04 := by
  have h₁ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 2) t
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 128.5) t
  rw [show (2:ℝ)-1/2 = 3/2 by norm_num,show (2:ℝ)+2 = 4 by norm_num] at h₁
  rw [show (128.5:ℝ)-1/2 = 128 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<128.5+2+|t|)
    (show 128.5+2+|t| ≤ (2:ℝ)^5*(4+|t|)*1.02 by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₁,h₂,he,log_pi,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02),
    euler_two χ t,euler_large χ t]

end SpectralChen.Intervals.Rows.Ordered.Shift
