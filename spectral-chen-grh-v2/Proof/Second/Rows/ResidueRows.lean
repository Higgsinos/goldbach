import Second.Rows.Residues

/-! Assigning the residue modes to the actual prime factors of each
completed row. The window can be a proper subset of either factor band. -/
noncomputable section
namespace Second.Rows
open Finset
open scoped Classical

def zeroMode (m : ℕ) (Z M Y θ : ℝ) : ModeRow m Z M Y θ where
  indices := ∅
  freqSq := fun _ => 0
  mass_nonneg := fun _ _ => le_rfl
  capC := by simp [pairMass]; norm_num
  smallC := fun _ => by simp [pairMass]
  pairC := fun _ => by simp [pairMass]
  massB := 0
  massB_nonneg := le_rfl
  capB := by norm_num
  massB_bound := by norm_num
  smallB := fun _ => rfl
  pairB := fun _ => Or.inl rfl

theorem window_factor_subset {N t : ℕ} {Z M : ℝ} (ht : t ∈ sample N)
    {P : Finset ℕ} (hp : P ⊆ activeBand N Z M) :
    P.filter (fun q => q ∣ N-t) ⊆ bandC (N-t) Z M := by
  rw [band_coordinates ht]
  exact filter_subset_filter _ hp

def residueRows (N : ℕ) (Z M Y θ : ℝ) (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18) :
    ∀ t : ℕ, ModeRow (N-t) Z M Y θ := fun t =>
  if hrow : t ∈ sample N then
    residueMode ht hu (PC.filter fun q => q ∣ N-t) (PB.filter fun q => q ∣ N-t)
      (window_factor_subset hrow hPC) (window_factor_subset hrow hPB) (hdim t hrow)
  else zeroMode (N-t) Z M Y θ

theorem residueRows_C {N t : ℕ} {Z M Y θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).DC = crossSignal PC (N-t) := by
  unfold residueRows
  rw [dif_pos hrow]
  exact residueMode_C ht hu _ _ _ _ _

theorem residueRows_B {N t : ℕ} {Z M Y θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ activeBand N Z M) (hPB : PB ⊆ activeBand N M Y)
    (hdim : ∀ t ∈ sample N, ellC (N-t) Z M + ellB (N-t) M Y ≤ 18)
    (hrow : t ∈ sample N) :
    (residueRows N Z M Y θ ht hu PC PB hPC hPB hdim t).DB = crossSignal PB (N-t) := by
  unfold residueRows
  rw [dif_pos hrow]
  exact residueMode_B ht hu _ _ _ _ _

/-- A C-mode window of primes with upper cutoff at most M. -/
theorem activeBand_mono {N : ℕ} {Z U V : ℝ} (hUV : U ≤ V) :
    activeBand N Z U ⊆ activeBand N Z V := by
  intro q hq
  obtain ⟨hp,hu⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hp,hu.trans hUV⟩

/-- A lower endpoint for the assigned mode may be moved inside the band
without adding any coordinates. -/
theorem activeBand_subwindow {N : ℕ} {Z A U V : ℝ} (hZA : Z ≤ A) (hUV : U ≤ V) :
    activeBand N A U ⊆ activeBand N Z V := by
  intro q hq
  obtain ⟨hq,hu⟩ := mem_filter.mp hq
  obtain ⟨hq,hp,hn,ha⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hp,hn,hZA.trans_lt ha⟩,hu.trans hUV⟩

namespace Cell
variable {N : ℕ} (cell : Cell N)

/-- The weighted C-pair signal is calculated in two-dimensional residue
mode space and evaluated on the product modulus of each pair. -/
theorem Cmass_residue_progressions (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime)
    (hm : ∀ t ∈ sample N, cell.Cmass t = crossSignal P (N-t)) :
    cell.average (fun t => cell.Cmass t * cell.FF t) =
      ∑ q ∈ residueOne P, ∑ r ∈ residueTwo P, cell.normalizedProgression cell.FF (q*r) := by
  have hs : (∑ t ∈ sample N, weight N t*(cell.Cmass t*cell.FF t)) =
      ∑ t ∈ sample N, weight N t*cell.FF t*crossSignal P (N-t) := by
    apply sum_congr rfl
    intro t ht
    rw [hm t ht]
    ring
  unfold average normalizedProgression
  rw [hs,crossSignal_swap _ _ _ hp]
  simp only [div_eq_mul_inv,sum_mul]

/-- The analogous upper signed B-pair moment uses the very same primes
and progressions. -/
theorem Bmass_residue_progressions (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime)
    (hm : ∀ t ∈ sample N, cell.Bmass t = crossSignal P (N-t)) :
    cell.average (fun t => cell.Bmass t * cell.VV t) =
      ∑ q ∈ residueOne P, ∑ r ∈ residueTwo P, cell.normalizedProgression cell.VV (q*r) := by
  have hs : (∑ t ∈ sample N, weight N t*(cell.Bmass t*cell.VV t)) =
      ∑ t ∈ sample N, weight N t*cell.VV t*crossSignal P (N-t) := by
    apply sum_congr rfl
    intro t ht
    rw [hm t ht]
    ring
  unfold average normalizedProgression
  rw [hs,crossSignal_swap _ _ _ hp]
  simp only [div_eq_mul_inv,sum_mul]

end Cell
end Second.Rows
