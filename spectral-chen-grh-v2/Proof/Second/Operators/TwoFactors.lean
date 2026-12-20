import Second.Rows.Classification

/-! Values at the boundary between the counted layers and the reflected
costs.  The hypotheses describe the factorization of a single integer. -/
namespace Second.Rows.ModeRow
noncomputable section
open Finset

variable {m : ℕ} {Z M Y θ : ℝ} (r : ModeRow m Z M Y θ)

theorem squarefree_trace (hs : Squarefree m) : r.ESq = 0 := by
  unfold ESq squareTrace
  apply sum_eq_zero
  intro q hq
  obtain ⟨hp, _, hd⟩ := mem_filter.mp hq
  have hd' : q*q ∣ m := by rwa [← pow_two]
  exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hs q
    (Nat.prime_of_mem_primeFactors hp)) hd')

/-- Both factors in H.  The entire scalar response is retained and
neither reflected moment charges this row. -/
theorem two_high_factors (h : ℝ) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hZM : Z ≤ M) (hMY : M ≤ Y) (hs : Squarefree m) (hk : K m Z = 0)
    (hc : ellC m Z M = 0) (hb : ellB m M Y = 0) (hh : ellH m Y = 2) :
    m.primeFactorsList.length = 2 ∧ r.value h = 1 ∧
      fOrders m Z M Y = 0 ∧ gOrders m Z M Y = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [no_low_squarefree_card hZM hMY hk hs, hc, hb, hh]
  · rw [r.value_at_zero hk, total, r.EC_small ht hu (by omega),
      r.EB_small (by omega), r.squarefree_trace hs, hc, hb]
    norm_num
  · simp [fOrders, hc, hb, hh]
  · simp [gOrders, hb]

/-- In the B,H configuration the remaining response is c₊. -/
theorem one_middle_factor (h : ℝ) (ht : 0 ≤ θ) (hu : θ ≤ 11/5000)
    (hZM : Z ≤ M) (hMY : M ≤ Y) (hs : Squarefree m) (hk : K m Z = 0)
    (hc : ellC m Z M = 0) (hb : ellB m M Y = 1) (hh : ellH m Y = 1) :
    m.primeFactorsList.length = 2 ∧ r.value h = cPlus θ ∧
      fOrders m Z M Y = 0 ∧ gOrders m Z M Y = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [no_low_squarefree_card hZM hMY hk hs, hc, hb, hh]
  · rw [r.value_at_zero hk, total, r.EC_small ht hu (by omega),
      r.EB_small (by omega), r.squarefree_trace hs, hc, hb]
    simp only [Nat.cast_zero, Nat.cast_one, cPlus, cMinus]
    ring
  · simp [fOrders, hc, hb, hh]
  · simp [gOrders, hb]

end
end Second.Rows.ModeRow
