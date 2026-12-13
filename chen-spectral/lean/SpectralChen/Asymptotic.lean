import SpectralChen.ReflectedSums
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From normalized moments to a quantitative lower bound

Everything below is conditional on explicitly stated moment estimates.
The filter quantifies over every sufficiently large even integer.
-/

noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def scale (σ : ℕ → ℝ) (N : ℕ) : ℝ :=
  σ N * N / (2 * Real.log N ^ 2)

theorem scale_pos {σ : ℕ → ℝ} {N : ℕ} (hN : 1 < N) (hσ : 0 < σ N) :
    0 < scale σ N := by
  have h : 1 < (N : ℝ) := by exact_mod_cast hN
  have hp := Real.log_pos h
  have hn : 0 < (N : ℝ) := by linarith
  unfold scale
  positivity

/-- A simultaneous error tolerance for the four moments. The signed term is retained. -/
structure FourErrors (w : WaveData) (N : ℕ) (H B M : ℝ) : Prop where
  cross : |w.crossPrime N H - 1| < 0.0001
  short : |w.shortMoment N H - B| < 0.0001
  defect : |w.defectMoment N H| < 0.0001
  long : |w.longMoment N H - M| < 0.0001

section Finite

variable {N : ℕ} {w : WaveData} {H B M : ℝ}

theorem net_of_errors (hB : B ≤ 0.12762) (hM : M ≤ 0.06926)
    (herr : FourErrors w N H B M) : 0.00135 < w.net N H := by
  unfold WaveData.net
  linarith only [hB, hM, (abs_lt.mp herr.cross).1, (abs_lt.mp herr.short).2,
    (abs_lt.mp herr.defect).2, (abs_lt.mp herr.long).2]

theorem represents_of_net (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (h : 0 < w.net N H) : Represents N := by
  apply represents_of_center_pos
  have hp := lt_of_lt_of_le h (hw.net_le hN hH)
  by_contra! hz
  have he : RCenter N = 0 := by omega
  simp [he] at hp

theorem represents_of_errors (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) (herr : FourErrors w N H B M) :
    Represents N :=
  represents_of_net hN hw hH (lt_trans (by norm_num) (net_of_errors hB hM herr))

theorem center_lower (hN : 5 ≤ N) (hw : LocalBounds N w) (hH : 0 < H)
    (hnet : 0.00135 < w.net N H) : H / 45 < (RCenter N : ℝ) := by
  have hu := hw.net_le hN hH
  have hr : 0 ≤ (RCenter N : ℝ) / H := by positivity
  have h : 1/45 < (RCenter N : ℝ) / H := by
    linarith only [hu, hnet, mul_le_mul_of_nonneg_right hw.b_le hr]
  replace h := (lt_div_iff₀ hH).mp h
  linarith

theorem quantitative_of_errors {σ : ℕ → ℝ} (hN : 5 ≤ N) (hw : LocalBounds N w)
    (hσ : 0 < σ N) (hB : B ≤ 0.12762) (hM : M ≤ 0.06926)
    (herr : FourErrors w N (scale σ N) B M) :
    (ROut N : ℝ) + σ N * N / (90 * Real.log N ^ 2) < (R₁ N : ℝ) + R₂ N := by
  have hc := center_lower hN hw (scale_pos (by omega) hσ) (net_of_errors hB hM herr)
  have he : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hd : σ N * N / (90 * Real.log N ^ 2) = scale σ N / 45 := by
    unfold scale
    rw [div_div]
    ring
  rw [he, hd]
  exact add_lt_add_right hc _

end Finite

def evenInfinity : Filter ℕ := atTop ⊓ principal {N | Even N}

theorem eventually_even_iff {p : ℕ → Prop} : (∀ᶠ N in evenInfinity, p N) ↔
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → p N := by
  rw [evenInfinity, eventually_inf_principal, eventually_atTop]
  rfl

theorem eventually_even_ge (k : ℕ) : ∀ᶠ N in evenInfinity, k ≤ N :=
  eventually_even_iff.mpr ⟨k, fun _ h _ => h⟩

structure FourLimits (σ : ℕ → ℝ) (w : ℕ → WaveData) (B M : ℝ) : Prop where
  cross : Tendsto (fun N => (w N).crossPrime N (scale σ N)) evenInfinity (𝓝 1)
  short : Tendsto (fun N => (w N).shortMoment N (scale σ N)) evenInfinity (𝓝 B)
  defect : Tendsto (fun N => (w N).defectMoment N (scale σ N)) evenInfinity (𝓝 0)
  long : Tendsto (fun N => (w N).longMoment N (scale σ N)) evenInfinity (𝓝 M)

/-- The mixed moment and its short-wave counterpart have the same limit.
Their difference gives the third entry of `FourLimits`. -/
structure MomentLimits (σ : ℕ → ℝ) (w : ℕ → WaveData) (B D M : ℝ) : Prop where
  cross : Tendsto (fun N => (w N).crossPrime N (scale σ N)) evenInfinity (𝓝 1)
  short : Tendsto (fun N => (w N).shortMoment N (scale σ N)) evenInfinity (𝓝 B)
  signed : Tendsto (fun N => (w N).signedMoment N (scale σ N)) evenInfinity (𝓝 D)
  shortG : Tendsto (fun N => (w N).shortG N (scale σ N)) evenInfinity (𝓝 D)
  long : Tendsto (fun N => (w N).longMoment N (scale σ N)) evenInfinity (𝓝 M)

variable {σ : ℕ → ℝ} {w : ℕ → WaveData} {B D M : ℝ}

theorem MomentLimits.four (h : MomentLimits σ w B D M) : FourLimits σ w B M := by
  refine ⟨h.cross, h.short, ?_, h.long⟩
  simp only [WaveData.defect_eq]
  simpa only [sub_self] using h.signed.sub h.shortG

theorem FourLimits.net (h : FourLimits σ w B M) :
    Tendsto (fun N => (w N).net N (scale σ N)) evenInfinity (𝓝 (3/20 - B - 3/10*M)) := by
  have hn := (((h.cross.const_mul (3/20)).sub h.short).sub h.defect).sub
    (h.long.const_mul (3/10))
  simpa only [WaveData.net, mul_one, sub_zero] using hn

private theorem eventually_error {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto f evenInfinity (𝓝 c)) :
    ∀ᶠ N in evenInfinity, |f N - c| < 0.0001 := by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h 0.0001 (by norm_num)

theorem FourLimits.errors (h : FourLimits σ w B M) :
    ∀ᶠ N in evenInfinity, FourErrors (w N) N (scale σ N) B M := by
  filter_upwards [eventually_error h.cross, eventually_error h.short,
    eventually_error h.defect, eventually_error h.long] with N hc hs hd hl
  exact ⟨hc, hs, by simpa only [sub_zero] using hd, hl⟩

theorem quantitative_of_moments (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N)) (hlim : FourLimits σ w B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∀ᶠ N in evenInfinity, (ROut N : ℝ) + σ N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N := by
  filter_upwards [eventually_even_ge 5, hw, hσ, hlim.errors] with N hN hwN hs he
  exact quantitative_of_errors hN hwN hs hB hM he

theorem eventuallyChen_of_moments (hσ : ∀ᶠ N in evenInfinity, 0 < σ N)
    (hw : ∀ᶠ N in evenInfinity, LocalBounds N (w N)) (hlim : FourLimits σ w B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen := by
  apply eventually_even_iff.mp
  filter_upwards [eventually_even_ge 5, hw, hσ, hlim.errors] with N hN hwN hs he
  exact represents_of_errors hN hwN (scale_pos (by omega) hs) hB hM he

end SpectralChen
