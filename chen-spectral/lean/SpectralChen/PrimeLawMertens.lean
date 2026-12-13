import SpectralChen.PrimeSampling

/-!
# The logarithmic prime weight

Discrete partial summation reduces the weighted law to the prime
number theorem for the Chebyshev function. The harmonic comparison is
made at real endpoints before taking the limit.
-/

noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Chebyshev
open scoped Classical Topology

def offset (n : ℕ) :=
  (∑ p ∈ Nat.primesLE n, bias p) - theta n / n - (harmonic n:ℝ)

theorem offset_step {n : ℕ} (hn : 1 ≤ n) :
    offset (n+1) - offset n = (theta n / n - 1) / ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : n+1 ∉ Nat.primesLE n := fun h => (Nat.not_succ_le_self n) (Nat.mem_primesLE.mp h).1
  unfold offset
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,Nat.primesLE_succ,harmonic_succ]
  split
  · rw [sum_insert hi,sum_insert hi,bias]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

theorem offset_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |offset n| ≤ C + ε*harmonic n ∧ |theta n/n| ≤ 2 := by
  have hp := tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp ε hε)
  let m := k+1
  have h (n : ℕ) (hn : m ≤ n) : |offset n| ≤ |offset m| + ε*harmonic n := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply le_add_of_nonneg_right
      exact mul_nonneg hε.le ((log_natCast_nonneg (m+1)).trans (log_add_one_le_harmonic m))
    | succ n hn ih =>
      have hv := hk n (by unfold m at hn; omega)
      rw [Real.dist_eq] at hv
      have hs := offset_step (n:=n) (by unfold m at hn; omega)
      calc
        _ ≤ |offset n| + |offset (n+1)-offset n| := by
          simpa only [add_sub_cancel] using abs_add_le (offset n) (offset (n+1)-offset n)
        _ ≤ |offset m| + ε*harmonic n + ε/((n:ℝ)+1) := by
          rw [hs,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
          exact add_le_add ih (div_le_div_of_nonneg_right hv.le (by positivity))
        _ = _ := by rw [harmonic_succ]; push_cast; ring
  refine ⟨|offset m|,?_⟩
  filter_upwards [eventually_ge_atTop m,Metric.tendsto_nhds.mp hp 1 one_pos] with n hn hl
  rw [Real.dist_eq] at hl
  change |theta n/n - 1| < 1 at hl
  exact ⟨h n hn,abs_le.mpr (by obtain ⟨_,_⟩ := abs_lt.mp hl; constructor <;> linarith)⟩

theorem prime_bias_limit :
    Tendsto (fun X : ℝ => (∑ p ∈ Nat.primesLE ⌊X⌋₊, bias p) / log X)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  obtain ⟨C,hC⟩ := offset_bound hh
  obtain ⟨k,hk⟩ := eventually_atTop.mp hC
  filter_upwards [eventually_ge_atTop (k:ℝ),eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_gt_atTop ((C+ε/2+3)/(ε/2)))] with X hx hX ht
  let n := ⌊X⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hX.le)
  have hp := log_pos hX
  have h₁ : log X ≤ (harmonic n:ℝ) := by
    refine (log_le_log (by linarith) ?_).trans (log_add_one_le_harmonic n)
    simpa [n] using (Nat.lt_floor_add_one X).le
  have h₂ : (harmonic n:ℝ) ≤ 1+log X :=
    (harmonic_le_one_add_log n).trans (add_le_add_right
      (log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))) _)
  obtain ⟨h₃,h₄⟩ := hk n (Nat.le_floor hx)
  have h₅ := (div_lt_iff₀ hh).mp ht
  have h₆ := mul_le_mul_of_nonneg_left h₂ hh.le
  unfold offset at h₃
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
  obtain ⟨ha,hb⟩ := abs_le.mp h₃
  obtain ⟨hc,hd⟩ := abs_le.mp h₄
  change C+ε/2+3 < log X * (ε/2) at h₅
  constructor <;> linarith only [h₁,h₂,h₅,h₆,ha,hb,hc,hd]

end SpectralChen.Sampling