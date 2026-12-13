import SpectralChen.SamplingDraw
import SpectralChen.PrimeLaw

/-!
# One step of ordered prime sampling

The logarithmic quantile has a continuous uniform limiting law inside
the open unit interval. The terminal quantile is localized directly
by the endpoints of its support.
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Wave
open scoped Classical Topology

variable {d : ℕ → ℕ} {z u t : ℝ}

theorem Scale.budget_limit (h : Scale d z) :
    Tendsto (fun N => budget N (d N)/log N) atTop (𝓝 z) := by
  simpa only [budget,rpow_one,mul_one] using h.cdf 1 one_pos

theorem Scale.options_nonempty (h : Scale d z) :
    ∀ᶠ N : ℕ in atTop, (options N (d N)).Nonempty := by
  filter_upwards [h.budget_limit.eventually (lt_mem_nhds h.pos)] with N hn
  by_contra he
  have hh := not_nonempty_iff_eq_empty.mp he
  change 0 < (∑ p ∈ options N (d N), bias p) / log N at hn
  simp [hh] at hn

theorem Scale.next_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, nextPrime N (d N) u ∈ options N (d N) := by
  filter_upwards [h.options_nonempty] with N hn
  exact ((positive_bias N (d N)).chosen hn ⟨hu.1,hu.2.le⟩).1

theorem Scale.final_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, finalPrime N (d N) u ∈ lastPrimes N (d N) := by
  filter_upwards [h.last.eventually (lt_mem_nhds (inv_pos.mpr h.pos))] with N hn
  have hs : (lastPrimes N (d N)).Nonempty := by
    by_contra he
    have hh := not_nonempty_iff_eq_empty.mp he
    simp [lastWeight,hh] at hn
  exact ((positive_last N (d N)).chosen hs ⟨hu.1,hu.2.le⟩).1

theorem Scale.dist_limit (h : Scale d z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => distFn (options N (d N)) bias ⌊(height N (d N))^t⌋₊)
      atTop (𝓝 t) := by
  have hv := (h.cdf t ht.1).div h.budget_limit h.pos.ne'
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at hv
  refine hv.congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
    with N hn hN
  let X := height N (d N)
  have hX : 1 < X := hn
  have hp : X^t ≤ X :=
    (rpow_le_rpow_of_exponent_le hX.le ht.2.le).trans_eq (rpow_one _)
  have he : (options N (d N)).filter (· ≤ ⌊X^t⌋₊) = primesTo N (d N) (X^t) := by
    ext p
    simp only [options,mem_filter,primesTo_eq,Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans (Nat.floor_mono hp),h.1.2⟩,h.2⟩,h.1.1⟩⟩
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  change (accum N (d N) (X^t)/log N) / (budget N (d N)/log N) =
    distFn (options N (d N)) bias ⌊X^t⌋₊
  rw [distFn,he,div_div_div_cancel_right₀ hl.ne']
  rfl

theorem Scale.next_fraction (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => log (nextPrime N (d N) u)/log (height N (d N))) atTop (𝓝 u) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ha hu.1)
    have hs₀ := (max_lt_iff.mp hs).2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hs₀,hs'.trans hu.2⟩).eventually (gt_mem_nhds hs')] with N hn hx hh
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : X^s < (nextPrime N (d N) u:ℝ) := by
      rw [← Nat.floor_lt (by positivity)]
      exact lt_of_not_ge (mt ((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mp hh.not_ge)
    refine (max_lt_iff.mp hs).1.trans ((lt_div_iff₀ (log_pos hv)).mpr ?_)
    rw [← log_rpow hX]
    exact log_lt_log (by positivity) hp
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ha hu.2)
    have hs₁ := (lt_min_iff.mp hs').2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hu.1.trans hs,hs₁⟩).eventually (lt_mem_nhds hs),h.next_mem hu]
      with N hn hx hh hm
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : (nextPrime N (d N) u:ℝ) ≤ X^s :=
      (Nat.le_floor_iff (by positivity)).mp
        (((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mpr hh.le)
    have hp₀ : 0 < (nextPrime N (d N) u:ℝ) := by
      exact_mod_cast (positive_bias N (d N)).index _ hm
    refine lt_of_le_of_lt ((div_le_iff₀ (log_pos hv)).mpr ?_) (lt_min_iff.mp hs').1
    rw [← log_rpow hX]
    exact log_le_log hp₀ hp

theorem Scale.next_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (nextPrime N (d N) u)) atTop (𝓝 (z*u)) := by
  refine (h.limit.mul (h.next_fraction hu)).congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1)] with N hn
  have hl := log_pos hn
  rw [len,width]
  field_simp

theorem Scale.final_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (finalPrime N (d N) u)) atTop (𝓝 z) := by
  have ht : Tendsto (fun N : ℕ => log 4/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_top
  refine tendsto_near h.limit ht ?_
  filter_upwards [h.valid,h.final_mem hu] with N hn hp
  let q := finalPrime N (d N) u
  let X := height N (d N)
  have hN : 0 < N := hn.1.trans hn.2
  have hd : 0 < (d N:ℝ) := by exact_mod_cast hn.1
  have hx : 0 < X := by unfold X height; positivity
  obtain ⟨_,hq,_,ha,hb⟩ := mem_filter.mp hp
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hs : (q:ℝ) ≤ X := by
    rw [show X = (N:ℝ)/d N from rfl,le_div_iff₀ hd,mul_comm]
    exact_mod_cast (show d N*q ≤ N by unfold q; omega)
  have hl : X ≤ 4*q := by
    rw [show X = (N:ℝ)/d N from rfl,div_le_iff₀ hd,mul_assoc,mul_comm (q:ℝ)]
    exact_mod_cast ha
  have h₁ := log_le_log hx hl
  rw [log_mul (by norm_num) hq₀.ne'] at h₁
  change |log X/log N - log q/log N| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hq₀ hs))]
  exact div_le_div_of_nonneg_right (by linarith only [h₁]) (log_natCast_nonneg _)

theorem Scale.next (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Scale (fun N => d N * nextPrime N (d N) u) (z-z*u) where
  pos := sub_pos.mpr (mul_lt_of_lt_one_right h.pos hu.2)
  valid := by
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    exact ⟨Nat.mul_pos hn.1 ((positive_bias _ _).index _ hm),option_size hn.1 hm⟩
  limit := by
    refine (h.limit.sub (h.next_tends hu)).congr' ?_
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    have hd : 0 < d N := hn.1
    have hN : 0 < N := hd.trans_le hn.2
    have hp := (positive_bias _ _).index _ hm
    have hv : 0 < height N (d N) := by unfold height; positivity
    rw [width,len,width,← sub_div,← log_div hv.ne' (by positivity)]
    unfold height
    rw [Nat.cast_mul,div_div]

end SpectralChen.Sampling