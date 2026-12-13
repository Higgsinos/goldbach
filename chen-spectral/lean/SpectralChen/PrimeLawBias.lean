import SpectralChen.PrimeLawFactors
import SpectralChen.PrimeLawMertens

/-!
# The cumulative logarithmic law for varying residual heights
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {d : ℕ → ℕ} {z : ℝ}

theorem log_nat_top : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem Scale.height_top (h : Scale d z) :
    Tendsto (fun N => height N (d N)) atTop atTop := by
  have hl := (Tendsto.pos_mul_atTop h.pos h.limit log_nat_top)
  refine (tendsto_exp_atTop.comp hl).congr' ?_
  filter_upwards [h.valid,eventually_gt_atTop 1] with N hn hN
  have hd : 0 < d N := hn.1
  have hv : 0 < height N (d N) := by unfold height; positivity
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  simp only [Function.comp_apply,width,div_mul_cancel₀ _ hx.ne',exp_log hv]

theorem tendsto_near {f g u : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (hu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ N : ℕ in atTop, |g N-f N| ≤ u N) : Tendsto f atTop (𝓝 a) := by
  have h : Tendsto (fun N => g N-f N) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he hu
  simpa only [sub_zero,sub_sub_cancel] using hg.sub h

theorem Scale.cdf (h : Scale d z) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N => accum N (d N) ((height N (d N))^t) / log N) atTop (𝓝 (z*t)) := by
  let x (N : ℕ) := (height N (d N))^t
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop ht).comp h.height_top
  have hr : Tendsto (fun N : ℕ => log (x N) / log N) atTop (𝓝 (z*t)) := by
    refine (h.limit.mul_const t).congr' ?_
    filter_upwards [h.height_top.eventually (eventually_gt_atTop 0)] with N hn
    change 0 < height N (d N) at hn
    rw [width]
    unfold x
    rw [log_rpow hn]
    ring
  have hg : Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE ⌊x N⌋₊, bias p) / log N)
      atTop (𝓝 (z*t)) := by
    have hu := (prime_bias_limit.comp hx).mul hr
    rw [one_mul] at hu
    refine hu.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [Function.comp_apply]
    field_simp
  have hu : Tendsto (fun N : ℕ => 3/√(log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp log_nat_top)
  refine tendsto_near hg hu ?_
  filter_upwards [h.valid,eventually_gt_atTop 1] with N hn hN
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  rw [← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (excluded_bias hN hn.1 hn.2 (x N)) hp.le).trans_eq ?_
  have hsq := sq_sqrt hp.le
  have hs := sqrt_pos.mpr hp
  rw [div_eq_div_iff hp.ne' hs.ne']
  linear_combination 3*hsq

end SpectralChen.Sampling