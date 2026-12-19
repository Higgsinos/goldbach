import Chen.Tail.HalfCorrections
import Chen.Tail.HalfPrimeSpectrum
import SpectralChen.Transfer.GlobalResolventPrimeCap

/-!
# Both prime readings on the entire half-line

All the congruence, clock, and lattice inputs are discharged here.
The only hypothesis about L-functions is GRH in the open strip.
-/
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open High Real

variable {N q : ℕ}

theorem prime_estimates (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (hq : Mark N q) :
    (primeData N q).Estimates := by
  have hr := rad_ge hL
  have hr' : 15 ≤ rad N := by linarith only [hr]
  have hmin : 3 ≤ log N * v (P (rad N) ++ seven) := by
    have hv := v_lower G hr'
    rw [div_le_iff₀ (by linarith only [hr] : 0 < rad N)] at hv
    unfold rad at hv ⊢
    linarith only [hv]
  have hpr : ∀ p ∈ P (rad N), 9 ≤ p ∧ q.Coprime p := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_P.mp hp
    refine ⟨by omega,?_⟩
    rcases hq.1 with rfl | h
    · exact Nat.coprime_one_left _
    exact (Nat.coprime_primes h.1 h₁).mpr (by rintro rfl; exact h.2.not_ge h₃)
  constructor
  · exact lt_trans (by norm_num) (P_base G hr)
  · exact p_odd
  · exact P_scale G hr
  · intro J I A hIJ ha hact _
    exact prime_lattice (by omega) hq.pos (by linarith only [hL]) (P_seven_nodup _)
      (fun _ => mem_P_seven hr') hpr hmin hIJ ha hact
  · intro A ha _ hs
    exact prime_spectrum G hn hL hq ha hs

theorem prime_inputs (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (hq : Mark N q) :
    PrimeInput N (halfZ N) q (P (rad N)) (key (rad N) (P (rad N)))
      (primeReference (P (rad N)) q) := by
  have hr := rad_ge hL
  exact prime_input (P_seven_nodup _) (fun _ => mem_P_seven (by linarith : 15 ≤ rad N))
    (key_root hr p_odd).le (prime_estimates G hn hL hq)

theorem positive_readings (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    PositiveReadings N := by
  intro q hq i ha hb hs
  obtain ⟨hp,hz,_,hd⟩ := mark_mem hq
  have h : Mark N q := ⟨Or.inr ⟨hp,hz⟩,(hp.coprime_iff_not_dvd.mpr hd).symm⟩
  exact (prime_inputs G hn hL h).marked hn he hp ha hb hs

theorem negative_reading (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    NegativeReading N := by
  have h : Mark N 1 := ⟨Or.inl rfl,Nat.coprime_one_right _⟩
  rw [NegativeReading,mul_comm]
  exact (prime_inputs G hn hL h).unmarked hn he

theorem prime_rows (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    (1-0.000616)*B .first N (halfZ N) ≤ S .first N (halfZ N) 1 ∧
    debit .first N (halfZ N) (halfY N) ≤ 0.797727*B .first N (halfZ N) :=
  ⟨unmarked_lower hn hL he (negative_reading G hn hL he),
    ordinary_upper G hn hL he (positive_readings G hn hL he)⟩

#print axioms prime_rows
end SignedReflection.Packets.HalfLine
