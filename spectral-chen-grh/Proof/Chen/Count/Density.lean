import Chen.Count.DensityMass
import Chen.GRH.CriticalStrip

/-! A lower bound for the normalising product at every cutoff
up to exp(log N / 10). Only the tail cutoff is needed here. -/
noncomputable section
namespace SignedReflection.Packets.Quantitative
open SpectralChen.Intervals.Rows Finset Real LocalProduct

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- A uniform bound for any cutoff no larger than exp(t). -/
theorem density_lower (N : ℕ) {t u : ℝ} (ht : 4 ≤ t) (hu : u ≤ exp t) :
    1 / 2 ≤ V N u * (2*t+4) := by
  let s := (range (⌊u⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)
  have hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp t := by
    intro p hp
    obtain ⟨hr, hpr, h3, -⟩ := mem_filter.mp hp
    have hb : p ≤ ⌊u⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
    have h₀ : 0 ≤ u := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hb
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),h3,
      ((Nat.cast_le.mpr hb).trans (Nat.floor_le h₀)).trans hu⟩
  have hp := product_odd s (exp t) (one_le_exp_iff.mpr (by linarith))
    fun p h => (hs p h).2
  have hm := mass_bound s t ht fun p h =>
    ⟨(hs p h).1,(hs p h).2.1,(hs p h).2.2.2⟩
  exact hp.trans (mul_le_mul_of_nonneg_left hm (V_pos N u).le)

theorem density (N : ℕ) (hN : 42.28 ≤ log N) (u : ℝ)
    (hu : u ≤ exp (log N / 10)) : 42.28 / 25 ≤ V N u * log N := by
  have hd := density_lower N (by linarith only [hN] : 4 ≤ log N / 10) hu
  have h : 42.28 / 25 * (2*(log N/10)+4) ≤ (1/2) * log N := by
    linarith only [hN]
  apply le_of_mul_le_mul_right _ (by linarith only [hN] : 0 < 2*(log N/10)+4)
  linarith only [h, mul_le_mul_of_nonneg_right hd (log_natCast_nonneg N)]

end SignedReflection.Packets.Quantitative
