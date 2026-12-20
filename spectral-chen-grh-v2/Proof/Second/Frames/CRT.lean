import Second.Frames.TensorSpectrum

/-! Chinese remaindering of the complete multiplicative character families.
The product is taken at the physical modulus, including the zero extension
on nonunits. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

def level (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

abbrev LocalFamily (s : Finset ℕ) := ∀ p : s, DirichletCharacter ℂ p.val

def toCharacter (s : Finset ℕ) (χ : LocalFamily s) : DirichletCharacter ℂ (level s) :=
  ∏ p : s, DirichletCharacter.changeLevel (dvd_prod_of_mem (fun q => q) p.property) (χ p)

def localEval (s : Finset ℕ) (χ : LocalFamily s) (n : ℕ) : ℂ :=
  ∏ p : s, χ p n

theorem level_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < level s :=
  Nat.pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero)

theorem toCharacter_eval {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (χ : LocalFamily s) (n : ℕ) : toCharacter s χ n = localEval s χ n := by
  by_cases h : n.Coprime (level s)
  · unfold toCharacter localEval
    let f (p : s) : DirichletCharacter ℂ (level s) :=
      DirichletCharacter.changeLevel (dvd_prod_of_mem (fun q => q) p.property) (χ p)
    have hunit : IsUnit (n : ZMod (level s)) := (ZMod.isUnit_iff_coprime _ _).2 h
    have hp (t : Finset s) : (∏ p ∈ t, f p) (n : ZMod (level s)) =
        ∏ p ∈ t, f p (n : ZMod (level s)) := by
      induction t using Finset.induction_on with
      | empty => simp [MulChar.one_apply hunit]
      | insert p t hp ih => rw [prod_insert hp, prod_insert hp, MulChar.mul_apply, ih]
    change (∏ p, f p) (n : ZMod (level s)) = _
    rw [hp]
    apply prod_congr rfl
    intro p hp
    have hdiv : p.val ∣ level s := dvd_prod_of_mem (fun q => q) p.property
    have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd (χ p) hdiv
      (ZMod.unitOfCoprime n h)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdiv] at hc
    change f p (n : ZMod (level s)) = _
    exact hc
  · have hu : ¬ IsUnit (n : ZMod (level s)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu]
    unfold level at h
    rw [Nat.coprime_prod_right_iff] at h
    push Not at h
    obtain ⟨p,hp,hcp⟩ := h
    unfold localEval
    symm
    apply prod_eq_zero (mem_univ ⟨p,hp⟩)
    apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

theorem toCharacter_principal (s : Finset ℕ) :
    toCharacter s (fun _ => 1) = 1 := by
  unfold toCharacter
  apply prod_eq_one
  intro p hp
  exact map_one _

private theorem coprime_erase {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {p : ℕ}
    (hp : p ∈ s) : p.Coprime (level (s.erase p)) := by
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have hq' := mem_erase.mp hq
  apply (hs p hp).coprime_iff_not_dvd.mpr
  intro hd
  exact hq'.1 ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs q hq'.2)).mp hd).symm

private theorem isolate_unit {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (p : s) (a : (ZMod p.val)ˣ) :
    ∃ n : ℕ, (n : ZMod p.val) = a ∧
      ∀ q : s, q ≠ p → (n : ZMod q.val) = 1 := by
  letI : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
  have hcop := coprime_erase hs p.property
  have hmod : (a.val.val : ℕ) ≡ 1 [MOD p.val.gcd (level (s.erase p.val))] := by
    rw [hcop.gcd_eq_one]
    simp [Nat.ModEq, Nat.mod_one]
  obtain ⟨n,hnp,hno⟩ := Nat.chineseRemainder' hmod
  refine ⟨n, ?_, ?_⟩
  · simpa [← ZMod.natCast_eq_natCast_iff] using hnp
  intro q hq
  have hneq : q.val ≠ p.val := fun hh => hq (Subtype.ext hh)
  have hd : q.val ∣ level (s.erase p.val) :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hneq,q.property⟩)
  exact (by
    have h' := hno.of_dvd hd
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at h')

theorem toCharacter_injective {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Function.Injective (toCharacter s) := by
  intro χ ψ h
  funext p
  ext1 a
  obtain ⟨n,hn,hother⟩ := isolate_unit hs p a
  have h' := congrArg (fun χ : DirichletCharacter ℂ (level s) => χ (n : ZMod (level s))) h
  rw [toCharacter_eval hs, toCharacter_eval hs] at h'
  have he (θ : LocalFamily s) :
      localEval s θ n = θ p a := by
    unfold localEval
    rw [prod_eq_single p]
    · rw [hn]
    · intro q hq hneq
      rw [hother q hneq, map_one]
    · simp
  rwa [he χ, he ψ] at h'

theorem card_level {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (level s).totient = ∏ p ∈ s, p.totient := by
  induction s using Finset.induction_on with
  | empty => simp [level]
  | @insert p t hpt ih =>
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp := hs p (mem_insert_self p t)
    have hc : p.Coprime (level t) := by
      unfold level
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact hp.coprime_iff_not_dvd.mpr (fun hd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hd ▸ hq))
    unfold level at *
    rw [prod_insert hpt, prod_insert hpt, Nat.totient_mul hc, ih ht]

theorem card_family {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Fintype.card (LocalFamily s) = Fintype.card (DirichletCharacter ℂ (level s)) := by
  letI : NeZero (level s) := ⟨(level_pos hs).ne'⟩
  have he (p : s) : Fintype.card (DirichletCharacter ℂ p.val) = p.val.totient := by
    letI : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [Fintype.card_pi, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [he]
  rw [prod_coe_sort s Nat.totient, card_level hs]

def completeCharacters {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    LocalFamily s ≃ DirichletCharacter ℂ (level s) :=
  Equiv.ofBijective (toCharacter s) ⟨toCharacter_injective hs,
    (Fintype.bijective_iff_injective_and_card _).2 ⟨toCharacter_injective hs, card_family hs⟩ |>.2⟩

end
end Second.Frames



