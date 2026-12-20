import Second.Flow.FastWords
import SpectralChen.Transfer.GlobalResolventExpTable

namespace Second.Flow.Compact

open SpectralChen.Resolvent.Finite (expUnit prec lower inverse_bound expUnit_pos)
open SpectralChen.Lanes (lane testPower test_power_ok)
open Real

/-- Directed decay for an arbitrary positive height-grid denominator. -/
def directedDecayRate (k : ℕ) : ℕ :=
  (expUnit*prec+lower 1 k-1)/lower 1 k

def fastCheck (H k : ℕ) : Bool :=
  let r := directedDecayRate k
  let n := H*k/2+1
  decide (0 < k ∧ expUnit*prec ≤ r*lower 1 k) && testPower n r (fastWord H k)

theorem fastCheck_sound {H k : ℕ} (h : fastCheck H k=true) :
    (∀ i ≤ H*k/2,exp (-(i:ℝ)/k) ≤ lane (fastWord H k) i/(expUnit:ℝ)) ∧
      (∀ i ≤ H*k/2,lane (fastWord H k) i ≤ SpectralChen.Lanes.E) := by
  simp only [fastCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hstart,hcap,hstep⟩ := test_power_ok h.2
  have hs := expUnit_pos
  have hk : 0 < k := h.1.1
  have hr : exp (-(1/(k:ℝ))) ≤ directedDecayRate k/(expUnit:ℝ) := by
    rw [le_div_iff₀ hs,mul_comm]
    exact inverse_bound hk h.1.2
  refine ⟨?_,fun i hi => hcap i (by omega)⟩
  intro i hi
  induction i with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_div,exp_zero]
    exact (one_le_div hs).mpr (by exact_mod_cast hstart)
  | succ i ih =>
    rw [show -(↑(i+1:ℕ):ℝ)/k = -(i:ℝ)/k + -(1/(k:ℝ)) by push_cast; ring,exp_add]
    apply (mul_le_mul (ih (by omega)) hr (exp_pos _).le (by positivity)).trans
    have ht : (lane (fastWord H k) i:ℝ)*directedDecayRate k ≤ (lane (fastWord H k) (i+1):ℝ)*expUnit := by
      exact_mod_cast hstep i (by omega)
    field_simp
    simpa only [mul_comm (expUnit:ℝ)] using ht

end Second.Flow.Compact
