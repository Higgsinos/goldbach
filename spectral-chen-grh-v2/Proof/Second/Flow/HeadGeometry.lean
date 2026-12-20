import Second.Flow.CompactPackedHead
import Second.Flow.ActualClock
import SpectralChen.Clocks.GlobalLaneSplit

namespace Second.Flow.Compact

open Real Finset Second.Early
open Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite (log_bound)
open scoped Classical
noncomputable section

lemma head_full_29 (p : ℕ) :
    p∈headPrimes.take 29 ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (153/32) := by
  have he : (headPrimes.take 29).toFinset = SpectralChen.Resolvent.Finite.opening.toFinset := by decide
  rw [←List.mem_toFinset,he,List.mem_toFinset]
  exact SpectralChen.Lanes.opening_iff

lemma head_large_mem {Z : ℝ} (k : ℕ) (hZ : 153/32 ≤ Z) (t : Tick) (ht : t∈headTicks k 29) :
    t.prime∈lowPrimes Z := by
  have hmem : t.prime∈headPrimes.take 29 := by
    rw [←headTicks_data k 29 (by decide)]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  obtain ⟨hpr,h3,hp⟩ := (head_full_29 _).mp hmem
  exact lowPrime_mem hpr h3 (hp.trans (exp_le_exp.mpr hZ))

lemma actualHead_29_mem (Z : ℝ) (k : ℕ) (p : I Z) :
    p∈actualHead Z k 29 ↔ (p.val:ℝ) ≤ exp (153/32) := by
  unfold actualHead
  rw [mem_filter,headTicks_data k 29 (by decide),head_full_29]
  have hpr := lowPrime_spec p.property
  simp [hpr.1,hpr.2.1]

end
end Second.Flow.Compact
