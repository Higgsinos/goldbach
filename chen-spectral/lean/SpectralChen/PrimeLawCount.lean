import SpectralChen.PrimeLawBias
import SpectralChen.PrimeLawInterval

/-!
# Prime counts on the final interval of a varying scale
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Asymptotics
open scoped Classical Topology

variable {d : ℕ → ℕ} {z : ℝ}

theorem count_scaled {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => (Nat.primeCounting ⌊c*X⌋₊:ℝ)*log X/X) atTop (𝓝 c) := by
  have hp : Tendsto (fun X : ℝ => (Nat.primeCounting ⌊X⌋₊:ℝ)/(X/log X)) atTop (𝓝 1) := by
    exact (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with X hX
      exact div_ne_zero (by linarith : X ≠ 0) (log_pos hX).ne')).mp Nat.isEquivalent_primeCounting
  have ht : Tendsto (fun X : ℝ => c*X) atTop atTop :=
    Tendsto.pos_mul_atTop hc tendsto_const_nhds tendsto_id
  have hl : Tendsto (fun X : ℝ => log (c*X)/log X) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=log c)).div_atTop tendsto_log_atTop
    have hu := hh.add_const 1
    rw [zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hv := log_pos hX
    rw [log_mul hc.ne' (by linarith : X ≠ 0),add_div,div_self hv.ne']
  have hu := ((hp.comp ht).mul_const c).div hl one_ne_zero
  rw [one_mul,div_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_gt_atTop 1)] with X hX hf
  change 1 < c*X at hf
  have h₁ := log_pos hf
  have h₂ := log_pos hX
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp

theorem count_limit :
    Tendsto (fun X : ℝ => (Nat.primeCounting ⌊X⌋₊:ℝ)*log X/X) atTop (𝓝 1) := by
  simpa only [one_mul] using count_scaled one_pos

theorem Scale.count (h : Scale d z) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => ((primesTo N (d N) (c*height N (d N))).card:ℝ)*log N/height N (d N))
      atTop (𝓝 (c*z⁻¹)) := by
  let X (N : ℕ) := height N (d N)
  have hx : Tendsto X atTop atTop := h.height_top
  have hi := h.limit.inv₀ h.pos.ne'
  have hg : Tendsto (fun N : ℕ => (Nat.primeCounting ⌊c*X N⌋₊:ℝ)*log N/X N)
      atTop (𝓝 (c*z⁻¹)) := by
    refine (((count_scaled hc).comp hx).mul hi).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [Function.comp_apply,width,← show X N = height N (d N) from rfl]
    field_simp
  have ht : Tendsto (fun N : ℕ => (log (X N))^2/X N) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hx
  have hu : Tendsto (fun N : ℕ => 2*log N/log 2*log N/X N) atTop (𝓝 0) := by
    have hh := ((ht.mul (hi.pow 2)).const_mul (2/log 2))
    rw [zero_mul,mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [width,← show X N = height N (d N) from rfl]
    field_simp
  refine tendsto_near hg hu ?_
  filter_upwards [h.valid] with N hn
  have hL := log_natCast_nonneg N
  have h₁ : 0 ≤ X N := by unfold X height; positivity
  change |(Nat.primeCounting ⌊c*X N⌋₊:ℝ)*log N/X N -
    ((primesTo N (d N) (c*X N)).card:ℝ)*log N/X N| ≤ _
  rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_nonneg hL,abs_of_nonneg h₁]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (primesTo_card_error hn.1 hn.2 _) hL) h₁

theorem Scale.last (h : Scale d z) :
    Tendsto (fun N => lastWeight N (d N)) atTop (𝓝 z⁻¹) := by
  have hh := ((h.count (c:=3/4) (by norm_num)).sub
    (h.count (c:=1/4) (by norm_num))).const_mul 2
  rw [show 2*(3/4*z⁻¹-1/4*z⁻¹) = z⁻¹ by ring] at hh
  refine hh.congr' ?_
  filter_upwards [h.valid] with N hn
  have hd : 0 < d N := hn.1
  have hN : 0 < N := hd.trans_le hn.2
  rw [lastWeight,last_card hn.1 hn.2,height]
  field_simp

end SpectralChen.Sampling