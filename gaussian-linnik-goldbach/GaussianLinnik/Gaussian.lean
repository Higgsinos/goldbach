import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Prime

open scoped BigOperators

namespace GaussianLinnik

/-- The ramified Gaussian prime `1 + i`. -/
def varpi : GaussianInt := ⟨1, 1⟩

def Even (z : GaussianInt) : Prop := varpi ∣ z

/-- The exponents are positive and may repeat. -/
def RepresentsExactly (z : GaussianInt) (k : ℕ) : Prop :=
  ∃ (p q : GaussianInt) (e : Fin k → ℕ),
    Prime p ∧ Prime q ∧ (∀ i, 0 < e i) ∧ z = p + q + ∑ i, varpi ^ e i

def RepresentsAtMost (z : GaussianInt) (k : ℕ) : Prop :=
  ∃ j ≤ k, RepresentsExactly z j

theorem RepresentsExactly.atMost {z : GaussianInt} {j k : ℕ}
    (h : RepresentsExactly z j) (hjk : j ≤ k) : RepresentsAtMost z k :=
  ⟨j, hjk, h⟩

@[simp] theorem norm_varpi : varpi.norm = 2 := by decide

theorem prime_of_norm_two {z : GaussianInt} (hz : z.norm = 2) : Prime z := by
  apply Irreducible.prime
  refine ⟨?_, ?_⟩
  · intro h
    have hnorm := Zsqrtd.norm_eq_one_iff.mpr h
    rw [hz] at hnorm
    contradiction
  · intro a b hab
    have hnorm : (2 : ℕ) = a.norm.natAbs * b.norm.natAbs := by
      simpa [hz, Zsqrtd.norm_mul, Int.natAbs_mul] using
        congrArg (fun x : GaussianInt => x.norm.natAbs) hab
    have htwo : Irreducible (2 : ℕ) := Nat.prime_two
    simpa only [Nat.isUnit_iff, Zsqrtd.norm_eq_one_iff] using htwo.isUnit_or_isUnit hnorm

theorem prime_varpi : Prime varpi := prime_of_norm_two norm_varpi

theorem representsExactly_of_shift_eq_zero {z : GaussianInt} {k : ℕ}
    (e : Fin k → ℕ) (he : ∀ i, 0 < e i) (h : z - ∑ i, varpi ^ e i = 0) :
    RepresentsExactly z k :=
  ⟨varpi, -varpi, e, prime_varpi, prime_varpi.neg, he, by simpa using sub_eq_zero.mp h⟩

theorem representsExactly_zero : RepresentsExactly 0 0 :=
  representsExactly_of_shift_eq_zero Fin.elim0 (fun i => Fin.elim0 i) (by simp)

theorem representsAtMost_zero (k : ℕ) : RepresentsAtMost 0 k :=
  representsExactly_zero.atMost (Nat.zero_le k)

/-- At zero, an exact six-power representation uses exponents `6,2,2,2,2,2`. -/
theorem representsExactly_zero_six : RepresentsExactly 0 6 := by
  refine ⟨⟨-1, -1⟩, ⟨1, -1⟩, (fun j => if j = 0 then 6 else 2),
    prime_of_norm_two (by decide), prime_of_norm_two (by decide), by decide, by decide⟩

theorem Even.sub_sum_pow {z : GaussianInt} {k : ℕ} (hz : Even z)
    (e : Fin k → ℕ) (he : ∀ i, 0 < e i) : Even (z - ∑ i, varpi ^ e i) := by
  exact dvd_sub hz (Finset.dvd_sum fun i _ => by simpa using pow_dvd_pow varpi (he i))

/-- Subtracting a multiple of `varpi ^ (v + 1)` preserves exact divisibility at `v`. -/
theorem fixed_val_shift {z : GaussianInt} {v k : ℕ} (e : Fin k → ℕ)
    (hz : varpi ^ v ∣ z) (hz' : ¬ varpi ^ (v + 1) ∣ z)
    (he : ∀ i, v + 1 ≤ e i) :
    let h := z - ∑ i, varpi ^ e i
    (varpi ^ v ∣ h) ∧ (¬ varpi ^ (v + 1) ∣ h) ∧ h ≠ 0 := by
  let s : GaussianInt := ∑ i, varpi ^ e i
  have hs : varpi ^ (v + 1) ∣ s := Finset.dvd_sum fun i _ => pow_dvd_pow _ (he i)
  change (varpi ^ v ∣ z - s) ∧ (¬ varpi ^ (v + 1) ∣ z - s) ∧ z - s ≠ 0
  have hnext : ¬ varpi ^ (v + 1) ∣ z - s := by
    intro h
    exact hz' (by simpa only [sub_add_cancel] using dvd_add h hs)
  exact ⟨dvd_sub hz ((pow_dvd_pow _ (Nat.le_succ v)).trans hs), hnext,
    fun h => hnext (h ▸ dvd_zero _)⟩

/-- The norm bounds the powers of `varpi` dividing a nonzero Gaussian integer. -/
theorem exists_varpi_valuation {z : GaussianInt} (hz : z ≠ 0) :
    ∃ v : ℕ, (varpi ^ v ∣ z) ∧ ¬ varpi ^ (v + 1) ∣ z := by
  have hfinite : FiniteMultiplicity varpi z := by
    refine ⟨z.norm.natAbs, ?_⟩
    rintro ⟨a, ha⟩
    have hn : z.norm.natAbs = 2 ^ (z.norm.natAbs + 1) * a.norm.natAbs := by
      have hp := map_pow (Zsqrtd.normMonoidHom (d := -1)) varpi (z.norm.natAbs + 1)
      change (varpi ^ (z.norm.natAbs + 1)).norm = varpi.norm ^ (z.norm.natAbs + 1) at hp
      rw [norm_varpi] at hp
      simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hp, Int.natAbs_pow] using
        congrArg (fun x : GaussianInt => x.norm.natAbs) ha
    have ha0 : a ≠ 0 := by
      intro h
      apply hz
      rw [ha, h, mul_zero]
    have ha1 : 1 ≤ a.norm.natAbs :=
      Nat.succ_le_of_lt (Int.natAbs_pos.mpr (fun h => ha0 (GaussianInt.norm_eq_zero.mp h)))
    have hlt : z.norm.natAbs < 2 ^ (z.norm.natAbs + 1) :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))
    exact hlt.not_ge ((Nat.le_mul_of_pos_right _ ha1).trans hn.ge)
  exact ⟨multiplicity varpi z, pow_multiplicity_dvd _ _,
    hfinite.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)⟩

/-- A positive finite weighted coefficient extracts one supported representation. -/
theorem representsExactly_of_weighted_sum_pos {ι W : Type*} [AddCommMonoid W] [Preorder W]
    {z : GaussianInt} {k : ℕ}
    (s : Finset ι) (weight : ι → W) (p q : ι → GaussianInt) (e : ι → Fin k → ℕ)
    (support : ∀ j ∈ s, weight j ≠ 0 →
      Prime (p j) ∧ Prime (q j) ∧ (∀ i, 0 < e j i) ∧
        z = p j + q j + ∑ i, varpi ^ e j i)
    (hpos : 0 < ∑ j ∈ s, weight j) : RepresentsExactly z k := by
  obtain ⟨j, hj, hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  exact ⟨p j, q j, e j, support j hj hweight⟩

end GaussianLinnik
