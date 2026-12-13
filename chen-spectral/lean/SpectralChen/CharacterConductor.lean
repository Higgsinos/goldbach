import SpectralChen.LargeSieveCharacters
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Conductors and coprimality in character sums

The passage to a primitive character must retain the unit condition at
the complementary divisor. We keep this condition explicitly, even when
the conductor and that divisor have common prime factors.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open DirichletCharacter
variable {r q : ℕ} [NeZero q]

omit [NeZero q] in
theorem induced_nat (ξ : DirichletCharacter ℂ r) {l : ℕ} (h : q = r*l)
    (n : ℕ) : changeLevel (show r ∣ q from ⟨l,h⟩) ξ (n : ZMod q) =
      if n.Coprime l then ξ n else 0 := by
  have hd : r ∣ q := ⟨l,h⟩
  by_cases hq : n.Coprime q
  · have hl : n.Coprime l := (Nat.coprime_mul_iff_right.mp (h ▸ hq : n.Coprime (r*l))).2
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq
    rw [ite_eq_left hl]
    have he := changeLevel_eq_cast_of_dvd ξ hd hu.unit
    rw [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
    exact he
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hq)]
    split_ifs with hl
    · have hr : ¬n.Coprime r := fun hr =>
        hq (by rw [h]; exact Nat.coprime_mul_iff_right.mpr ⟨hr, hl⟩)
      exact (MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime _ _).mp hr)).symm
    · rfl

theorem conductor_decomposition (χ : DirichletCharacter ℂ q) :
    0 < χ.conductor ∧ χ.conductor ∣ q ∧ χ.primitiveCharacter.IsPrimitive ∧
    (χ.primitiveCharacter = 1 ↔ χ = 1) ∧
    ∀ n : ℕ, χ n =
      if n.Coprime (q / χ.conductor) then χ.primitiveCharacter n else 0 := by
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_, ?_⟩
  · rw [← changeLevel_eq_one_iff χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  · intro n
    have he := induced_nat χ.primitiveCharacter (Nat.mul_div_cancel' χ.conductor_dvd_level).symm n
    rwa [changeLevel_primitiveCharacter] at he

theorem induced_conductor (ξ : DirichletCharacter ℂ r) (hξ : ξ.IsPrimitive) (h : r ∣ q) :
    (changeLevel h ξ).conductor = r := by
  rw [conductor_changeLevel]
  exact hξ

theorem conductor_sum {M : Type*} [AddCommMonoid M] (F : DirichletCharacter ℂ q → M) :
    (∑ χ, F χ) = ∑ d ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars d.val,
      F (changeLevel (Nat.dvd_of_mem_divisors d.property) ξ) := by
  classical
  have hc (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ χ, ∑ d ∈ q.divisors.attach,
        if d.val = χ.conductor then F χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ _
      let d : {x // x ∈ q.divisors} := ⟨χ.conductor, hc χ⟩
      have he (k : {x // x ∈ q.divisors}) : k.val = χ.conductor ↔ k = d :=
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      have hd := Nat.dvd_of_mem_divisors d.property
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun ξ _ => changeLevel hd ξ)
      · intro ξ hξ
        have hp : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (induced_conductor ξ hp hd).symm⟩
      · exact fun _ _ _ _ he => changeLevel_injective hd he
      · intro χ hχ
        have he := (Finset.mem_filter.mp hχ).2
        obtain ⟨d,hd'⟩ := d
        dsimp only at he
        subst d
        exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · exact fun _ _ => rfl

end SpectralChen.LargeSieve
