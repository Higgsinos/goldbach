import SpectralChen.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range

/-! The central interval and the local information needed about the four waves. -/

namespace SpectralChen

def center (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)

theorem mem_center {N m : ℕ} : m ∈ center N ↔
    m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N := by
  simp [center]

theorem reflect_center {N m : ℕ} (hm : m ∈ center N) : N - m ∈ center N := by
  obtain ⟨hl, h₁, h₂, hc⟩ := mem_center.mp hm
  exact mem_center.mpr ⟨by omega, by omega, by omega,
    (Nat.coprime_self_sub_left hl.le).mpr hc⟩

theorem center_gt_one {N m : ℕ} (hN : 5 ≤ N) (hm : m ∈ center N) : 1 < m := by
  have := (mem_center.mp hm).2.1
  omega

/-- At each scale, `s` is the prime-column ratio of the second pair of waves. -/
structure WaveData where
  b : ℝ
  s : ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  U : ℕ → ℝ
  V : ℕ → ℝ

structure LocalBounds (N : ℕ) (w : WaveData) : Prop where
  b_pos : 0 < w.b
  b_le : w.b ≤ 2/5
  s_ge : 1 ≤ w.s
  left : ∀ m ∈ center N, Partner m → w.A m * w.B m ≤ w.b
  primeU : ∀ y ∈ center N, y.Prime → w.U y ^ 2 = 3/20
  primeV : ∀ y ∈ center N, y.Prime → w.U y * w.V y = 3/20 * w.s
  low : ∀ y ∈ center N, y.primeFactorsList.length ≤ 3 → 0 ≤ w.U y * w.V y

end SpectralChen
