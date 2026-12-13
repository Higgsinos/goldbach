import SpectralChen.MellinIntegrals
import SpectralChen.MellinMajorant

/-! # Quadratic vertical decay of the actual profile transforms -/
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave Set

structure Decay (f : ℝ → ℂ) : Prop where
  integrable : Integrable f
  bound : ∃ C : ℝ, 0 < C ∧ ∀ s, ‖f s‖ * ‖line s‖^2 ≤ C

lemma Decay.add {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    Decay (fun s => f s+g s) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  refine ⟨hf.integrable.add hg.integrable,C+D,by positivity,fun s => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (hf' _) (hg' _)

lemma Decay.scale {f : ℝ → ℂ} (hf : Decay f) (c : ℂ) : Decay (fun s => c * f s) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  refine ⟨hf.integrable.const_mul _,‖c‖*C+1,by positivity,fun s => ?_⟩
  rw [norm_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hf' _) (norm_nonneg c)).trans (le_add_of_nonneg_right zero_le_one)

theorem ramp_norm (a s : ℝ) : ‖ramp a s‖ * ‖line s‖^2 = Real.exp a := by
  rw [ramp,norm_div,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,line_re,mul_zero,sub_zero,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (line_norm_pos s).ne')]

lemma ramp_decay (a : ℝ) : Decay (ramp a) :=
  ⟨ramp_integrable a,Real.exp a,Real.exp_pos a,fun s => (ramp_norm a s).le⟩

lemma curve_decay (a : ℝ) : Decay (curve a) := by
  let C := ∫ b in Ioc 0 a, Real.exp b
  have hC : 0 ≤ C := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨curve_integrable a,C+1,by positivity,fun s => ?_⟩
  rw [curve]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (sq_nonneg _))
  rw [← integral_mul_const]
  simp_rw [ramp_norm]
  exact le_add_of_nonneg_right zero_le_one

theorem hatA_decay : Decay hatA := (ramp_decay a).scale _
theorem hatB_decay : Decay hatB := (ramp_decay b).scale _
theorem hatU_decay : Decay hatU := (ramp_decay c).scale _
theorem hatV_decay : Decay hatV :=
  ((((ramp_decay e).scale _).add ((curve_decay e).scale _)).add ((ramp_decay c).scale _)).scale _

end SpectralChen.Mellin
