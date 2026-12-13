import SpectralChen.CompactTransfer
import SpectralChen.DivisorExpansion

/-!
# From compact arithmetic matrix elements to the count

The wave data, singular series, factor count, cutoffs and normalization
are fixed. Arithmetic matrix elements, continuous integrals and the two
numerical bounds appear separately.
-/

noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def H (N : ℕ) := scale singularSeries N

theorem H_pos {N : ℕ} (hn : 1 < N) : 0 < H N :=
  scale_pos hn (singularSeries_pos N)

theorem waves_eventually : ∀ᶠ N in evenInfinity, LocalBounds N (reflectedWaves N) :=
  (eventually_even_ge 1024).mono fun _ hn => reflected_bounds hn

abbrev Observable := WaveData → ℕ → ℕ → ℝ

def total (f : Observable) (N : ℕ) := pairMean N (H N) (f (reflectedWaves N))
def rowMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onRows j N (f (reflectedWaves N)))
def colMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onCols j N (f (reflectedWaves N)))

/-- Values of compact shape integrals. The last two coordinates use
factor layers on the first and second side respectively. -/
structure Sections where
  bSq : ℕ → ℝ
  vSq : ℕ → ℝ
  paid : ℕ → ℝ
  high : ℕ → ℝ

structure ShapeLimits (s : Sections) (K B M : ℝ) : Prop where
  bSq : Tendsto s.bSq atTop (𝓝 (Wave.b / Wave.a))
  vSq : Tendsto s.vSq atTop (𝓝 K)
  paid : Tendsto s.paid atTop (𝓝 B)
  high : Tendsto s.high atTop (𝓝 M)

/-- Only a fixed factor cutoff occurs inside each arithmetic limit.
The equality of the limits for G U V and G U² is written as a
vanishing difference on the compact set. -/
structure CompactMoments (s : Sections) (K : ℝ) : Prop where
  prime : Tendsto (fun N => (reflectedWaves N).crossPrime N (H N)) evenInfinity (𝓝 1)
  totalBU : Tendsto (total WaveData.BU) evenInfinity (𝓝 (Wave.b / Wave.a))
  totalAU : Tendsto (total WaveData.AU) evenInfinity (𝓝 1)
  totalAV : Tendsto (total WaveData.AV) evenInfinity (𝓝 K)
  rowBU : ∀ j, Tendsto (rowMean WaveData.BU j) evenInfinity (𝓝 (s.bSq j))
  colAV : ∀ j, Tendsto (colMean WaveData.AV j) evenInfinity (𝓝 (s.vSq j))
  rowPaid : ∀ j, Tendsto (rowMean WaveData.paid j) evenInfinity (𝓝 (s.paid j))
  rowDefect : ∀ j, Tendsto (rowMean WaveData.defect j) evenInfinity (𝓝 0)
  colHigh : ∀ j, Tendsto (colMean WaveData.highCost j) evenInfinity (𝓝 (s.high j))

namespace CompactMoments
variable {s : Sections} {K B M : ℝ}

theorem row_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    {f : Observable} (hf : ∀ w : WaveData, 1 ≤ w.s → w.controlled (f w))
    {b : ℕ → ℝ} {z : ℝ} (hg : ∀ j, Tendsto (rowMean f j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (total f) evenInfinity (𝓝 z) := by
  apply exhaust_tendsto h.totalBU ((h.totalAU.add h.totalAV).const_mul 2)
    h.rowBU hc.bSq hg hb
  intro τ hτ
  refine ⟨1, fun j => ?_⟩
  filter_upwards [eventually_even_ge 1024] with N hN
  rw [one_mul]
  exact (reflectedWaves N).row_tail (hf _ (reflected_bounds hN).s_ge) hτ
    (H_pos (by omega)) j N

theorem col_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    Tendsto (total WaveData.highCost) evenInfinity (𝓝 M) := by
  apply exhaust_nonneg h.totalAV h.colAV hc.vSq h.colHigh hc.high
  intro j
  filter_upwards [eventually_even_ge 2] with N hN
  exact (reflectedWaves N).col_tail (H_pos hN) j N

theorem four (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    FourLimits singularSeries reflectedWaves B M := by
  refine ⟨h.prime, ?_, ?_, h.col_limit hc⟩
  · exact h.row_limit hc WaveData.paid_controlled h.rowPaid hc.paid
  · exact h.row_limit hc WaveData.defect_controlled (b := fun _ => 0)
      h.rowDefect tendsto_const_nhds

theorem quantitative (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
        (R₁ N : ℝ) + R₂ N :=
  eventually_even_iff.mp (quantitative_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM)

theorem ordinary (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen :=
  eventuallyChen_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM

end CompactMoments
end SpectralChen
