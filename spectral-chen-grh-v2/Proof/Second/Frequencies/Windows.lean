import Second.Frequencies.Discrepancy
import Second.Frequencies.Waves
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The physical harmonic window

The phase coordinate is logarithmic in the Mellin parameter. Its
Lebesgue reference mass is exactly the length of the phase interval. -/
noncomputable section
namespace Second.Frequencies

open Real Finset
open SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction

def window (Z T : ℝ) : Finset ℕ := Ioc ⌊exp Z⌋₊ ⌊exp T⌋₊

def phaseSpace (Z : ℝ) (n : ℕ) := log (log n / Z)

def mangoldtWeight (n : ℕ) := F n * Λ n

def trueWindow (N : ℕ) (Z T : ℝ) :=
  (window Z T).filter fun p => Nat.Prime p ∧ ¬ p ∣ N

def rotation (Z T : ℝ) (p : ℕ) := (2*π/log (T/Z)) * phaseSpace Z p

variable {n N : ℕ} {Z T u : ℝ}

theorem weight_nonneg (n : ℕ) : 0 ≤ mangoldtWeight n :=
  mul_nonneg (div_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))) ArithmeticFunction.vonMangoldt_nonneg

theorem weight_prime (hp : n.Prime) :
    mangoldtWeight n = 1/(n:ℝ) := by
  have hlog := log_pos (show (1:ℝ) < n by exact_mod_cast hp.one_lt)
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.pos
  rw [mangoldtWeight,F,ArithmeticFunction.vonMangoldt_apply_prime hp]
  field_simp

theorem mem_window :
    n ∈ window Z T ↔ exp Z < (n:ℝ) ∧ (n:ℝ) ≤ exp T := by
  rw [window, mem_Ioc, Nat.floor_lt (exp_pos Z).le, Nat.le_floor_iff (exp_pos T).le]

theorem logWindow (hZ : 0 < Z) (hn : n ∈ window Z T) :
    Z < log n ∧ log n ≤ T := by
  obtain ⟨h,hh⟩ := mem_window.mp hn
  exact ⟨(lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h,
         (log_le_iff_le_exp ((exp_pos _).trans h)).mpr hh⟩

theorem window_phase (hZ : 0 < Z) (hn : n ∈ window Z T) :
    phaseSpace Z n ∈ Set.Icc 0 (log (T/Z)) := by
  obtain ⟨h,hh⟩ := logWindow hZ hn
  have hp : 0 < log n / Z := div_pos (hZ.trans h) hZ
  exact ⟨log_nonneg ((one_le_div hZ).mpr h.le),
    log_le_log hp (div_le_div_of_nonneg_right hh hZ.le)⟩

theorem growth (hZ : 0 < Z) (hu : 0 ≤ u) : Z ≤ Z*exp u := by
  exact le_mul_of_one_le_right hZ.le (one_le_exp hu)

theorem cumulative_window (hZ : 0 < Z) (hZT : Z < T) (hu : u ∈ Set.Icc 0 (log (T/Z))) :
    cumulative (window Z T) mangoldtWeight (phaseSpace Z) u =
    ∑ m ∈ window Z (Z*exp u), mangoldtWeight m := by
  have hE : Z*exp u ≤ T := by
    rw [mul_comm,← le_div_iff₀ hZ]
    exact (le_log_iff_exp_le (div_pos (hZ.trans hZT) hZ)).mp hu.2
  unfold cumulative
  rw [← Finset.sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_window]
  constructor
  · rintro ⟨⟨h,hh⟩,hc⟩
    have hp := (exp_pos _).trans h
    have hl := (lt_log_iff_exp_lt hp).mpr h
    have he := (log_le_iff_le_exp (div_pos (hZ.trans hl) hZ)).mp hc
    have he' := (div_le_iff₀ hZ).mp he
    rw [mul_comm] at he'
    exact ⟨h,(log_le_iff_le_exp hp).mp he'⟩
  · rintro ⟨h,hh⟩
    have hp := (exp_pos _).trans h
    have hl := (lt_log_iff_exp_lt hp).mpr h
    refine ⟨⟨h,hh.trans (exp_le_exp.mpr hE)⟩,?_⟩
    apply (log_le_iff_le_exp (div_pos (hZ.trans hl) hZ)).mpr
    rw [div_le_iff₀ hZ,mul_comm]
    exact (log_le_iff_le_exp hp).mpr hh

theorem cumulative_mellin (g : GRH) (hZ : 9.875 ≤ Z) (hZT : Z < T) :
    ∀ u ∈ Set.Icc 0 (log (T/Z)),
      |cumulative (window Z T) mangoldtWeight (phaseSpace Z) u-u| ≤ 0.0066 := by
  intro u hu
  have hp : 0 < Z := by linarith
  rw [cumulative_window hp hZT hu]
  have h := mellin_discrepancy g hZ (growth hp hu.1)
  rwa [mul_div_cancel_left₀ (exp u) hp.ne', log_exp] at h

def deletion (N : ℕ) (Z T : ℝ) :=
  ∑ p ∈ window Z T \ trueWindow N Z T, mangoldtWeight p

theorem active_total (g : GRH) (hZ : 9.875 ≤ Z) (hZT : Z < T)
    (hd : deletion N Z T ≤ 0.0116) :
    log (T/Z) - 0.019 ≤ ∑ p ∈ trueWindow N Z T, 1/(p:ℝ) := by
  have hz : 0 < Z := by linarith
  have hh := mellin_discrepancy g hZ hZT.le
  have hsum : deletion N Z T + (∑ p ∈ trueWindow N Z T, 1/(p:ℝ)) =
      ∑ m ∈ window Z T, mangoldtWeight m := by
    unfold deletion
    have he : (∑ p ∈ trueWindow N Z T, 1/(p:ℝ)) =
        ∑ p ∈ trueWindow N Z T, mangoldtWeight p :=
      sum_congr rfl fun p hp => (weight_prime (mem_filter.mp hp).2.1).symm
    rw [he, Finset.sum_sdiff (show trueWindow N Z T ⊆ window Z T from filter_subset _ _)]
  change |(∑ m ∈ window Z T, mangoldtWeight m) - log (T/Z)| ≤ _ at hh
  linarith only [hd,hsum,(abs_le.mp hh).1]

theorem mode_bound (g : GRH) (hZ : 9.875 ≤ Z) (hZT : Z < T)
    (hd : deletion N Z T ≤ 0.0116) {j : ℕ} (hj : 0 < j)
    {e : ℝ} (he : 0.0066 * (1+j*(2*(3.1416:ℝ))) + 0.0116 ≤ e) :
    power (trueWindow N Z T) (fun p => 1/(p:ℝ)) (rotation Z T) j ≤ e^2 := by
  have hz : 0 < Z := by linarith
  have hr : 0 < log (T/Z) := log_pos ((one_lt_div hz).mpr hZT)
  let k := (j:ℝ)*(2*π/log (T/Z))
  have hk : 0 < k := by unfold k; positivity
  have hkr : k*log (T/Z)=j*(2*π) := by
    unfold k
    rw [mul_assoc,div_mul_cancel₀ _ hr.ne']
  have hcos : cos (k*log (T/Z))=1 := by rw [hkr, cos_nat_mul_two_pi]
  have hm : 0.0066*(1+k*log (T/Z))+0.0116 ≤ e := by
    rw [hkr]
    have hp := mul_le_mul_of_nonneg_left pi_lt_d4.le (Nat.cast_nonneg j)
    linarith only [he,hp]
  have hs : trueWindow N Z T ⊆ window Z T := filter_subset _ _
  apply power_of_projections
  intro a b
  have hu := projected_bound a b hr.le hk hcos (fun _ h => window_phase hz h)
    (cumulative_mellin g hZ hZT)
  have ht := projected_loss (window Z T) (trueWindow N Z T) mangoldtWeight (phaseSpace Z)
    a b k 0.0116 hs (fun i _ => weight_nonneg i) hd
  have hconv : (∑ p ∈ trueWindow N Z T, 1/(p:ℝ) * wave a b (j*rotation Z T p)) =
      ∑ p ∈ trueWindow N Z T, mangoldtWeight p * wave a b (k*phaseSpace Z p) := by
    refine sum_congr rfl fun p hp => ?_
    rw [weight_prime (mem_filter.mp hp).2.1]
    unfold rotation k
    rw [mul_assoc]
  rw [hconv]
  refine ht.trans ?_
  linarith only [hu, mul_le_mul_of_nonneg_right hm
    (sqrt_nonneg (a^2+b^2))]

end Second.Frequencies

