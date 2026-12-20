import Second.Frames.LocalSpectrum

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

theorem unitColumn_cast {p N n : ℕ} (hp : Nat.Prime p) (hn : n ≤ N) :
    unitColumn p (N : ZMod p) (n : ZMod p) = (localColumn N p n : ℂ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hunit : IsUnit (n : ZMod p) ↔ ¬ p ∣ n := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have he : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => (Nat.modEq_iff_dvd' hn).1 h.symm,
      fun h => ((Nat.modEq_iff_dvd' hn).2 h).symm⟩
  unfold unitColumn localColumn
  push_cast
  simp only [he]
  by_cases h : p ∣ n
  · have hh : ¬ IsUnit (n : ZMod p) := fun hh => hunit.1 hh h
    rw [MulChar.map_nonunit _ hh, ite_eq_left h]
    split_ifs <;> push_cast <;> ring
  · rw [MulChar.one_apply (hunit.2 h), ite_eq_right h]
    split_ifs <;> push_cast <;> ring

end
end Second.Frames

