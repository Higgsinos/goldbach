import SpectralChen.PrimeLawCount

/-!
# Prime laws and the uniform final count
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

theorem prime_limits : PrimeLimits where
  cdf h := h.cdf
  last h := h.last

theorem last_weight_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N →
      δ ≤ width N d → lastWeight N d ≤ B := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (count_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  have ht : Tendsto (fun N : ℕ => exp (δ*log N)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.pos_mul_atTop hδ tendsto_const_nhds log_nat_top)
  refine ⟨4/δ,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop K),eventually_gt_atTop 1] with N hN hn
  intro d hd hd' hw
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hd₀ : 0 < d := hd
  have hx : 0 < height N d := by unfold height; positivity
  have hu := (le_div_iff₀ hl).mp hw
  have hv : 0 < log (height N d) := lt_of_lt_of_le (by positivity) hu
  have hh : K ≤ height N d := hN.trans ((exp_le_exp.mpr hu).trans_eq (exp_log hx))
  have hk := hK _ hh
  let P := (Nat.primeCounting ⌊height N d⌋₊:ℝ)
  change P*log (height N d)/height N d < 2 at hk
  calc
    _ ≤ 2*(d:ℝ)*log N/N * P :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (last_card_le hd hd')) (by positivity)
    _ = 2 * (P*log (height N d)/height N d) / width N d := by
      have he : 2 * (P*log (height N d)/height N d) / width N d =
          2*P*log N/height N d := by
        rw [width]
        field_simp
      rw [he,height]
      field_simp
    _ ≤ 4/δ := div_le_div₀ (by positivity) (by linarith only [hk] : 2*
      (P*log (height N d)/height N d) ≤ 4) hδ hw

end SpectralChen.Sampling