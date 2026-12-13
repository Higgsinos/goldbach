import SpectralChen.Asymptotic

/-!
# A formulation with four separate arithmetic moments

When the signed term is evaluated directly, the contribution of `G U²` cancels.
No limit for that contribution is needed in this formulation.
-/

noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

namespace WaveData

def shortG₂ (w : WaveData) (N : ℕ) (H : ℝ) :=
  pairMean N H (fun m y => w.G₂ m * w.U y ^ 2)

theorem short_split (w : WaveData) (N : ℕ) (H : ℝ) :
    w.shortMoment N H = w.shortG N H + w.shortG₂ N H := by
  unfold shortMoment shortG shortG₂ pairMean
  simp only [add_mul, Finset.sum_add_distrib, add_div]

theorem net_eq_raw (w : WaveData) (N : ℕ) (H : ℝ) :
    w.net N H = 3/20 * w.crossPrime N H - w.shortG₂ N H - w.signedMoment N H -
      3/10 * w.longMoment N H := by
  rw [net, short_split, defect_eq]
  ring

end WaveData

structure RawLimits (σ : ℕ → ℝ) (w : ℕ → WaveData) (C D M : ℝ) : Prop where
  cross : Tendsto (fun N => (w N).crossPrime N (scale σ N)) evenInfinity (𝓝 1)
  square : Tendsto (fun N => (w N).shortG₂ N (scale σ N)) evenInfinity (𝓝 C)
  signed : Tendsto (fun N => (w N).signedMoment N (scale σ N)) evenInfinity (𝓝 D)
  long : Tendsto (fun N => (w N).longMoment N (scale σ N)) evenInfinity (𝓝 M)

variable {σ : ℕ → ℝ} {w : ℕ → WaveData} {C D M B : ℝ}

theorem MomentLimits.raw (h : MomentLimits σ w B D M) : RawLimits σ w (B-D) D M := by
  refine ⟨h.cross, ?_, h.signed, h.long⟩
  simpa only [WaveData.short_split, add_sub_cancel_left] using h.short.sub h.shortG

theorem RawLimits.net (h : RawLimits σ w C D M) :
    Tendsto (fun N => (w N).net N (scale σ N)) evenInfinity
      (𝓝 (3/20 - (C+D) - 3/10*M)) := by
  have hn := (((h.cross.const_mul (3/20)).sub h.square).sub h.signed).sub
    (h.long.const_mul (3/10))
  simpa only [WaveData.net_eq_raw, mul_one, sub_add_eq_sub_sub] using hn

theorem RawLimits.lower (h : RawLimits σ w C D M)
    (hB : C+D ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∀ᶠ N in evenInfinity, 0.0015 < (w N).net N (scale σ N) := by
  exact h.net.eventually (lt_mem_nhds (by linarith : 0.0015 < 3/20 - (C+D) - 3/10*M))

theorem RawLimits.quantitative (h : RawLimits σ w C D M)
    (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N))
    (hB : C+D ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∀ᶠ N in evenInfinity, (ROut N : ℝ) + σ N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N := by
  filter_upwards [eventually_even_ge 5, hσ, hw, h.lower hB hM] with N hN hs hwN hl
  have hc := center_lower hN hwN (scale_pos (by omega) hs) (lt_trans (by norm_num) hl)
  have he : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hd : σ N * N / (90 * Real.log N ^ 2) = scale σ N / 45 := by
    unfold scale
    rw [div_div]
    ring
  rw [he, hd]
  exact add_lt_add_right hc _

theorem RawLimits.eventuallyChen (h : RawLimits σ w C D M)
    (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N))
    (hB : C+D ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen := by
  apply eventually_even_iff.mp
  filter_upwards [eventually_even_ge 5, hσ, hw, h.lower hB hM] with N hN hs hwN hl
  exact represents_of_net hN hwN (scale_pos (by omega) hs) (lt_trans (by norm_num) hl)

end SpectralChen
