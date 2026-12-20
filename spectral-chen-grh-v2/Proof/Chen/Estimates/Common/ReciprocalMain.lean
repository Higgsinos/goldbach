import Chen.Estimates.Common.ReciprocalSymmetry

/-! The reflected mass of the actual ordered sample on the entire half-line. -/
noncomputable section
namespace SignedReflection.Reciprocal.Main
open Targets Real Finset SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
set_option maxHeartbeats 1000000
variable {N q : ℕ}

def longMass (d : Cell) (N q : ℕ) := ∑ r ∈ d.long, ∑ s ∈ d.long,
  d.G (log r) * d.G (log s) * d.W ((q:ℝ)*r*s/N)

theorem per_prime (g : GRH) (hn : 0 < N) (hL : 4600 ≤ log N)
    (hq : q.Prime) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (1.00052/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hs₀ : ∀ p ∈ d.long, 1500 ≤ log p := fun p hp => by
    have hh := (hs p hp).2
    unfold A at hh
    linarith only [hh,hL]
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      symmetric d hn hq hb.le (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, test (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound g hn hL hq hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]

theorem short_interval (hL : 4600 ≤ log N)
    (hq : q ∈ (infinite (log N) hL).short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,infinite_Q] at hq
  obtain ⟨hr,hpr,hz,-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  exact ⟨hpr,(lt_log_iff_exp_lt hq₀).mpr hz,(log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))⟩

theorem infinite_main (g : GRH) (hL : 4600 ≤ log N) :
    (infinite (log N) hL).L N (fun _ => 1) ≤ (N:ℝ)/6 * 0.2814 := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  let d := infinite (log N) hL
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hlo⟩
  have h₁ := grid g hL (d.short N) (fun _ hp => short_interval hL hp)
  have he : d.L N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [L_eq,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
    rfl
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (1.00052/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL (short_interval hL hq).1
        (short_interval hL hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]

#print axioms infinite_main
end SignedReflection.Reciprocal.Main
