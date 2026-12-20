import SpectralChen.Clocks.GlobalLaneSeries
import SpectralChen.Transfer.GlobalResolventQuote

/-! Integer generation and checking of the two exponential majorants. -/
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite

def rate (K : ℕ) :=
  (expUnit * prec + lower 1 (2*K) - 1) / lower 1 (2*K)

def fast (K n : ℕ) := power (rate (K/2)) n
def slow (K n : ℕ) := power (rate K) n
def proofRate (K n : ℕ) :=
  decide (0 < K ∧ expUnit * prec ≤ rate K * lower 1 (2*K)) &&
    testPower n (rate K) (slow K n)
def checkTables (K n : ℕ) :=
  decide (K = 2*(K/2)) && proofRate (K/2) n && proofRate K n

variable {K n : ℕ}

theorem checked (h : proofRate K n = true) :
    ExpTable K n (rate K) (slow K n) ∧ ∀ k < n, lane (slow K n) k ≤ Lanes.E := by
  simp only [proofRate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h0,hh,hr⟩ := test_power_ok h.2
  exact ⟨⟨h.1.1,h.1.2,h0,hr⟩,hh⟩

theorem tables_spec (h : checkTables K n = true) : Tables K n (fast K n) (slow K n) := by
  simp only [checkTables,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hh,hf⟩ := checked h.1.2
  obtain ⟨ht,hs⟩ := checked h.2
  exact ⟨⟨_,_,h.1.1,hh⟩,⟨_,ht⟩,hf,hs⟩

#print axioms tables_spec
end SpectralChen.Lanes
