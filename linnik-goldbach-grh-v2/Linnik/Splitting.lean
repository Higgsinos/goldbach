import Lean

/-! # Splitting positive powers of two

The cutoff argument used before (27) of `linnik12-proof.md`.
-/

namespace Linnik

/-- The sum of the powers of two with the given exponents. -/
def powTwoSum (exponents : List Nat) : Nat :=
  (exponents.map fun e => 2 ^ e).sum

private theorem split_one (es : List Nat) (hpos : ∀ e ∈ es, 0 < e)
    (hsum : 2 * es.length < powTwoSum es) :
    ∃ fs : List Nat, (∀ f ∈ fs, 0 < f) ∧
      fs.length = es.length + 1 ∧ powTwoSum fs = powTwoSum es := by
  induction es with
  | nil => simp [powTwoSum] at hsum
  | cons e es ih =>
    have he : 0 < e := hpos e (by simp)
    have hes : ∀ a ∈ es, 0 < a := fun a ha => hpos a (by simp [ha])
    cases e with
    | zero => omega
    | succ e =>
      cases e with
      | zero =>
        have htail : 2 * es.length < powTwoSum es := by
          change 2 * (es.length + 1) < 2 + powTwoSum es at hsum
          omega
        obtain ⟨fs, hfs, hlen, hvalue⟩ := ih hes htail
        refine ⟨1 :: fs, ?_, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · decide
          · exact hfs f hf
        · simp [hlen]
        · change 2 + powTwoSum fs = 2 + powTwoSum es
          rw [hvalue]
      | succ e =>
        refine ⟨e.succ :: e.succ :: es, ?_, by simp, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact Nat.succ_pos _
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact Nat.succ_pos _
            · exact hes f hf
        · change 2 ^ e.succ + (2 ^ e.succ + powTwoSum es) =
            2 ^ e.succ.succ + powTwoSum es
          rw [Nat.pow_succ 2 e.succ, Nat.mul_two]
          omega

/-- A sum of at most `k` positive powers of two can be split into exactly `k`
positive powers whenever its value is at least `2 * k`. -/
theorem exists_powTwo_split {k : Nat} {es : List Nat}
    (hpos : ∀ e ∈ es, 0 < e) (hlen : es.length ≤ k)
    (hsum : 2 * k ≤ powTwoSum es) :
    ∃ fs : List Nat, (∀ f ∈ fs, 0 < f) ∧
      fs.length = k ∧ powTwoSum fs = powTwoSum es := by
  induction k generalizing es with
  | zero => exact ⟨es, hpos, by omega, rfl⟩
  | succ k ih =>
    by_cases hk : es.length = k + 1
    · exact ⟨es, hpos, hk, rfl⟩
    · have hshort : es.length ≤ k := by omega
      obtain ⟨fs, hfs, hfLen, hfSum⟩ := ih hpos hshort (by omega)
      obtain ⟨gs, hgs, hgLen, hgSum⟩ := split_one fs hfs (by omega)
      exact ⟨gs, hgs, by omega, hgSum.trans hfSum⟩

/-- If no exactly `k` term representation exists, every representation with at
most `k` positive powers has value below the cutoff `2 * k`. -/
theorem powTwo_sum_lt_of_no_exact {k : Nat} {es : List Nat}
    (hpos : ∀ e ∈ es, 0 < e) (hlen : es.length ≤ k)
    (hnone : ¬ ∃ fs : List Nat, (∀ f ∈ fs, 0 < f) ∧
      fs.length = k ∧ powTwoSum fs = powTwoSum es) :
    powTwoSum es < 2 * k := by
  by_cases h : 2 * k ≤ powTwoSum es
  · exact False.elim (hnone (exists_powTwo_split hpos hlen h))
  · omega

end Linnik
