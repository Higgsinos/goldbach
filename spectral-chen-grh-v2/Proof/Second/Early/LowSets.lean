import Second.Early.PackedSource
import Second.Early.Data45
import Second.Rows.SquareCap
import SpectralChen.Reflection.GlobalOrderedArchEuler

/-! Complete low-prime sets for the three cutoffs of the
forty-two through fifty-six logarithmic cells. -/
noncomputable section
namespace Second.Early
open Finset Real Second.Flow
open Second.Rows.ActualDensity
open SpectralChen.Resolvent.Finite (prec lower log_bound)
open SpectralChen.Intervals.Rows.Quadratic.Mark
open scoped Classical

theorem lowPrimes_between {Z : ℝ} {a b : ℕ}
    (ha : (a:ℝ) ≤ exp Z) (hb : exp Z < (b:ℝ))
    (hgap : ∀ p : ℕ, a < p → p < b → ¬p.Prime) :
    lowPrimes Z=(range (a+1)).filter (fun p => p.Prime ∧ 3 ≤ p) := by
  ext p
  simp only [lowPrimes,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp,hpr,h3⟩
    refine ⟨?_,hpr,h3⟩
    have hle := (Nat.le_floor_iff (exp_pos Z).le).mp hp
    by_contra! hh
    have hpb : p < b := by exact_mod_cast hle.trans_lt hb
    exact hgap p hh hpb hpr
  · rintro ⟨hp,hpr,h3⟩
    exact ⟨Nat.le_floor ((show (p:ℝ) ≤ a by exact_mod_cast hp).trans ha),hpr,h3⟩

theorem low45_first :
    lowPrimes (520/128) = ((ticks45.take 15).map Tick.prime).toFinset := by
  have hlo : (53:ℝ) ≤ exp (520/128) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 53)).mp
      (by have h := log_bound (a:=520) (b:=128) (x:=53) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)
  have hhi : exp (520/128) < (59:ℝ) := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 59)).mp
    have h := log_lower (by norm_num : (0:ℝ) < 59) 188
    norm_num at h ⊢
    linarith
  rw [lowPrimes_between hlo hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low45_second :
    lowPrimes (552/128) = ((ticks45.take 20).map Tick.prime).toFinset := by
  have hlo : (73:ℝ) ≤ exp (552/128) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 73)).mp
      (by have h := log_bound (a:=552) (b:=128) (x:=73) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)
  have hhi : exp (552/128) < (79:ℝ) := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 79)).mp
    have h := log_lower (by norm_num : (0:ℝ) < 79) 202
    norm_num at h ⊢
    linarith
  rw [lowPrimes_between hlo hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem low45_third :
    lowPrimes (624/128) = ((ticks45.take 30).map Tick.prime).toFinset := by
  have hlo : (127:ℝ) ≤ exp (624/128) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 127)).mp
      (by have h := log_bound (a:=624) (b:=128) (x:=127) (by decide) (by decide) (by decide +kernel)
          norm_num at h ⊢
          exact h)
  have hhi : exp (624/128) < (131:ℝ) := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 131)).mp
    have h := log_lower (by norm_num : (0:ℝ) < 131) 225
    norm_num at h ⊢
    linarith
  rw [lowPrimes_between hlo hhi]
  · decide +kernel
  · intro p hp hq
    interval_cases p <;> decide

theorem vacant_lowPrimes (Z : ℝ) :
    vacant (r Z) ∅ = ∏ p ∈ lowPrimes Z,((p:ℝ)-2)/((p:ℝ)-1) := by
  unfold vacant
  rw [sdiff_empty]
  have h (p : I Z) : Second.Flow.weight (r Z) p false = ((p.val:ℝ)-2)/((p.val:ℝ)-1) := by
    simp [Second.Flow.weight,r] <;> ring_nf
  simp_rw [h]
  exact (Finset.prod_subtype (lowPrimes Z) (fun _ => Iff.rfl) (fun p : ℕ => ((p:ℝ)-2)/((p:ℝ)-1))).symm

theorem active_ge_vacant (N : ℕ) (Z : ℝ) : vacant (r Z) ∅ ≤ activeSurvival N Z := by
  rw [survival_factor N Z]
  exact mul_le_of_le_one_right (activeSurvival_pos N Z).le (Second.Rows.virtualSurvival_le_one N Z)

end Second.Early



