import SpectralChen.Concrete
import SpectralChen.IsometryCutoff

/-!
# The arithmetic and continuous parts on one set of parameters

All continuous limits in the exhaustion are theorems. The remaining
premises are fixed-cutoff arithmetic matrix elements and bounds on two
specific, untruncated simplex integrals.
-/

noncomputable section
namespace SpectralChen
open MeasureTheory
open Shape

def shapeSections : Sections where
  bSq j := sectionMean j (fun w => wave Wave.B w ^ 2)
  vSq j := sectionMean j (fun w => wave Wave.V w ^ 2)
  paid j := sectionMean j rowCost
  high j := sectionMean j longCost

def rowIntegral : ℝ := shapeIntegral 1 rowShape
def columnIntegral : ℝ := shapeIntegral 1 longShape

theorem shape_limits : ShapeLimits shapeSections Shape.K rowIntegral columnIntegral := by
  have hb := section_square mem_B
  rw [norm_B] at hb
  have hv := section_square mem_V
  rw [norm_V] at hv
  unfold rowIntegral columnIntegral
  rw [row_shape_integral,long_shape_integral]
  exact ⟨hb,hv,rowCost_tendsto,longCost_tendsto⟩

theorem transfer (h : CompactMoments shapeSections Shape.K) :
    FourLimits singularSeries reflectedWaves rowIntegral columnIntegral :=
  h.four shape_limits

theorem quantitative_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N :=
  h.quantitative shape_limits hB hM

theorem ordinary_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    EventuallyChen :=
  h.ordinary shape_limits hB hM

end SpectralChen
