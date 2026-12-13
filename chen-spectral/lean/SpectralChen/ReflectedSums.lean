import SpectralChen.Energy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact counts and normalized moments at one integer. We index every pair by
the partner `m`, so its prime coordinate is always `N - m`. -/

noncomputable section
namespace SpectralChen
open scoped Classical

def validRows (N : ℕ) (rows : Finset ℕ) :=
  rows.filter (fun m => Partner m ∧ (N-m).Prime)

def R₁ (N : ℕ) := ((Finset.range N).filter fun m => m.Prime ∧ (N-m).Prime).card
def R₂ (N : ℕ) := ((Finset.range N).filter fun m =>
  m.primeFactorsList.length = 2 ∧ (N-m).Prime).card
def ROut (N : ℕ) := (validRows N (Finset.range N \ center N)).card
def RCenter (N : ℕ) := (validRows N (center N)).card

theorem validRows_sum (N : ℕ) (rows : Finset ℕ) :
    ((validRows N rows).card : ℝ) =
    ∑ m ∈ rows, partnerWeight m * primeWeight (N-m) := by
  unfold validRows
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : Partner m <;> simp [partnerWeight, primeWeight, h]

theorem exact_count (N : ℕ) : R₁ N + R₂ N = ROut N + RCenter N := by
  suffices h : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N by exact_mod_cast h
  unfold R₁ R₂ ROut RCenter
  have hsub : center N ⊆ Finset.range N := Finset.filter_subset _ _
  rw [validRows_sum, validRows_sum, Finset.sum_sdiff hsub, ← Finset.sum_boole,
    ← Finset.sum_boole, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hp : Partner m ↔ m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
    rw [Partner, prime_iff_length, semiprime_iff_length]
  by_cases hy : (N-m).Prime
  · by_cases h : m.primeFactorsList.length = 1
    · simp [partnerWeight, primeWeight, hp, h, prime_iff_length.mpr h, hy]
    · simp [partnerWeight, primeWeight, hp, h, mt prime_iff_length.mp h, hy]
  · simp [primeWeight, hy]

theorem represents_of_center_pos {N : ℕ} (h : 0 < RCenter N) : Represents N := by
  obtain ⟨m, hm⟩ := Finset.card_pos.mp h
  obtain ⟨hc, hp, hy⟩ := Finset.mem_filter.mp hm
  obtain ⟨hlt, hu, _, _⟩ := mem_center.mp hc
  exact ⟨N-m, hy, by omega, by rwa [Nat.sub_sub_self hlt.le]⟩

def pairMean (N : ℕ) (H : ℝ) (f : ℕ → ℕ → ℝ) :=
  (∑ m ∈ center N, f m (N-m)) / H

theorem pairMean_nonneg {N : ℕ} {H : ℝ} {f : ℕ → ℕ → ℝ} (hH : 0 < H)
    (hf : ∀ m ∈ center N, 0 ≤ f m (N-m)) : 0 ≤ pairMean N H f :=
  div_nonneg (Finset.sum_nonneg hf) hH.le

namespace WaveData

variable (w : WaveData) (N : ℕ) (H : ℝ)

def crossPrime := pairMean N H (fun m y => w.F m * primeWeight y)
def longMoment := pairMean N H w.highCost
def shortMoment := pairMean N H (fun m y => (w.G m + w.G₂ m) * w.U y ^ 2)
def signedMoment := pairMean N H (fun m y => w.G m * (w.U y * w.V y))
def shortG := pairMean N H (fun m y => w.G m * w.U y ^ 2)
def defectMoment := pairMean N H w.defect

theorem defect_eq : w.defectMoment N H = w.signedMoment N H - w.shortG N H := by
  unfold defectMoment signedMoment shortG pairMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold defect
  ring

theorem total_energy : pairMean N H w.energy = w.shortMoment N H + w.defectMoment N H := by
  unfold shortMoment defectMoment pairMean
  simp_rw [energy_split, Finset.sum_add_distrib, add_div]

/-- The part of the reflection identity controlled by the four moments. -/
def net := 3/20 * w.crossPrime N H - w.shortMoment N H - w.defectMoment N H -
  3/10 * w.longMoment N H

end WaveData

namespace LocalBounds

variable {N : ℕ} {H : ℝ} {w : WaveData}

theorem energy_bound (hw : LocalBounds N w) (hN : 5 ≤ N) (hH : 0 < H) :
    3/20 * pairMean N H (fun m y => w.excess m * primeWeight y) ≤
      w.shortMoment N H + w.defectMoment N H + 3/10 * w.longMoment N H := by
  unfold WaveData.shortMoment WaveData.defectMoment WaveData.longMoment pairMean
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hH.le
  apply Finset.sum_le_sum
  intro m hm
  rw [← mul_assoc]
  exact hw.pointwise_energy hN m (reflect_center hm)

theorem all_returns (hw : LocalBounds N w) (hN : 5 ≤ N) (H : ℝ) :
    w.b * (3/20) * ((RCenter N : ℝ) / H) = w.net N H +
      pairMean N H (w.layer 2) + pairMean N H (w.layer 3) + pairMean N H w.highSquare +
      3/20 * pairMean N H (fun m y => w.J m * primeWeight y) := by
  unfold WaveData.net WaveData.crossPrime WaveData.shortMoment WaveData.defectMoment
    WaveData.longMoment pairMean RCenter
  rw [validRows_sum]
  simp only [← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_div_assoc]
  exact hw.pointwise_returns hN hm

theorem net_le (hw : LocalBounds N w) (hN : 5 ≤ N) (hH : 0 < H) :
    w.net N H ≤ w.b * (3/20) * ((RCenter N : ℝ) / H) := by
  rw [hw.all_returns hN H]
  have h2 := pairMean_nonneg (f := w.layer 2) hH
    (fun m hm => hw.small_layer_nonneg (by decide) m (reflect_center hm))
  have h3 := pairMean_nonneg (f := w.layer 3) hH
    (fun m hm => hw.small_layer_nonneg (by decide) m (reflect_center hm))
  have h4 := pairMean_nonneg (N := N) (f := w.highSquare) hH
    (fun m _ => w.high_nonneg m _)
  have hJ := pairMean_nonneg (N := N) (f := fun m y => w.J m * primeWeight y) hH
    (fun _ hm => hw.left_nonneg hm)
  linarith only [h2, h3, h4, hJ]

end LocalBounds
end SpectralChen
