import SpectralChen.CubatureZero

/-!
# Summing a certified family of tetrahedra

A mesh is specified by a measure identity. It can use any subdivision,
provided the volumes and the images of the uniform simplex are certified.
The two cell constructors cover a vanished full diagonal and a regular
weighted centroid, including independently vanished parities.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint
open Cubature

inductive CellBound (v : Vert → Triple) (b : ℝ) : Prop
  | skip (h : AffineData v) (hv : ∀ i, 0 ≤ len (v i)) (hp : ∃ i, 0 < len (v i))
      (hz : Part.Vanish .full v center) (hb : 0 ≤ b)
  | active (w : Vert → ℝ) (t u : ℝ) (h : Active v w)
      (ht : Selected .even v w t) (hu : Selected .odd v w u)
      (hb : bound v w t u ≤ b)

theorem CellBound.upper {v : Vert → Triple} {b : ℝ} (h : CellBound v b) :
    0 ≤ b ∧ (∫⁻ p, orderedCharge p ∂(uniform 3).map (sampleCell v)) ≤ ENNReal.ofReal b := by
  cases h with
  | skip h hv hp hz hb => exact ⟨hb,by rw [skip_cell hz h hv hp]; exact bot_le⟩
  | active w t u h ht hu hb =>
    obtain ⟨hn,he⟩ := h.selected_bound ht hu
    exact ⟨hn.trans hb,he.trans (ENNReal.ofReal_le_ofReal hb)⟩

variable {ι : Type} [Fintype ι]

def Covers (v : ι → Vert → Triple) (vol : ι → ℝ) :=
  simplex3.restrict chamber = ∑ i,
    ENNReal.ofReal (vol i) • (uniform 3).map (sampleCell (v i))

theorem mesh_upper {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i)) :
    high ≤ ∑ i, vol i * b i := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hc i).upper.1
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => hn i))).mp
  rw [high_sorted,show simplex3.restrict chamber = _ from hm,
    lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (hv i)]
  exact mul_le_mul_of_nonneg_left (hc i).upper.2 (bot_le)

theorem table_of_mesh {v : ι → Vert → Triple} {vol b : ι → ℝ}
    (hm : Covers v vol) (hv : ∀ i, 0 ≤ vol i) (hc : ∀ i, CellBound (v i) (b i))
    (hh : (∑ i, vol i * b i) ≤ 0.04311362)
    (ht : third ≤ 0.08448049) (h₂ : 0.831579237 ≤ massV 1) (h₃ : 0.252419037 ≤ massV 2) :
    Table := ⟨ht,(mesh_upper hm hv hc).trans hh,h₂,h₃⟩

end SpectralChen.Endpoint
