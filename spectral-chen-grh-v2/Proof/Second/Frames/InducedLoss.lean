import Second.Frames.AsymInduced
import Second.Frames.WideLong

/-! Induction of a primitive character preserves its long-window value at
units. If three long primes would already exceed the actual modulus,
at most two entries can be lost in that window. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Fourier
open DirichletCharacter

theorem bad_long_card {s : Finset ℕ} {m : ℕ} (hm : 0 < m) {R : ℝ}
    (hR : 1 ≤ R) (hs : ∀ p ∈ s, p.Prime ∧ R ≤ p) (hcap : (m:ℝ) < R^3) :
    (s.filter (fun p => p ∣ m)).card ≤ 2 := by
  let T := s.filter (fun p => p ∣ m)
  have hsub : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp').1,hd,hm.ne'⟩
  have hdiv : (∏ p ∈ T,p) ∣ m :=
    (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans m.prod_primeFactors_dvd
  have hprod : (∏ p ∈ T, (p:ℝ)) ≤ m := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hm hdiv)
  have hlow : R^T.card ≤ ∏ p ∈ T, (p:ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => (hs p (mem_filter.mp hp).1).2)
  change T.card ≤ 2
  by_contra! h
  have hc : 3 ≤ T.card := by omega
  have hpow := pow_le_pow_right₀ hR hc
  exact (not_le_of_gt hcap) (hpow.trans (hlow.trans hprod))

theorem induced_twist_loss {s : Finset ℕ} {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ R ≤ p)
    (hcap : (m:ℝ) < R^3) {v : ℕ → ℂ}
    (hv : ∀ p ∈ s, ‖v p‖ ≤ 1/√R) :
    ‖twist s v χ - twist s v χ.primitiveCharacter‖ ≤ 2/√R := by
  let T := s.filter (fun p => p ∣ m)
  have ht : T.card ≤ 2 := bad_long_card (NeZero.pos m) hR hs hcap
  unfold twist
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hh (p : ℕ) (hp : p ∈ s) :
      ‖v p*χ p-v p*χ.primitiveCharacter p‖ ≤ if p ∈ T then 1/√R else 0 := by
    by_cases h : p ∣ m
    · have hna : ¬ IsUnit (p : ZMod m) := by
        rw [ZMod.isUnit_iff_coprime, (hs p hp).1.coprime_iff_not_dvd]
        exact not_not_intro h
      rw [MulChar.map_nonunit _ hna, mul_zero, zero_sub, norm_neg, norm_mul,
        ite_eq_left (mem_filter.mpr ⟨hp,h⟩)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans (hv p hp)
    · have hu : p.Coprime m := (hs p hp).1.coprime_iff_not_dvd.mpr h
      have he := Rectangle.changeLevel_unit χ.conductor_dvd_level χ.primitiveCharacter hu
      rw [changeLevel_primitiveCharacter] at he
      have hn : p ∉ T := fun hp => h (mem_filter.mp hp).2
      rw [he, sub_self, norm_zero, ite_eq_right hn]
  refine (sum_le_sum hh).trans ?_
  rw [← sum_filter]
  have hT : s.filter (fun p => p ∈ T) = T := by
    ext p
    simp only [mem_filter,T]
    tauto
  rw [hT,sum_const,nsmul_eq_mul]
  have hcard : (T.card:ℝ) ≤ 2 := by exact_mod_cast ht
  have hnn : 0 ≤ 1/√R := by positivity
  exact (mul_le_mul_of_nonneg_right hcard hnn).trans_eq (by ring)

theorem induced_twist_bound {s : Finset ℕ} {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {R : ℝ} (hR : 4 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ R ≤ p)
    (hcap : (m:ℝ) < R^3) {v : ℕ → ℂ}
    (hv : ∀ p ∈ s, ‖v p‖ ≤ 1/√R) {K : ℝ}
    (hprim : ∀ r ∈ m.divisors.erase 1, ∀ χ ∈ primitives r, ‖twist s v χ‖ ≤ K) :
    ‖twist s v χ‖ ≤ K+1 := by
  have hd := induced_twist_loss χ (by linarith) hs hcap hv
  have hc : χ.conductor ∈ m.divisors.erase 1 :=
    mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
  have hp := hprim _ hc _ (mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)
  have h2 : 2/√R ≤ 1 := (div_le_one (Real.sqrt_pos.2 (by linarith))).mpr
    ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith))
  linarith only [norm_le_norm_sub_add (twist s v χ) (twist s v χ.primitiveCharacter), hd, hp, h2]

end
end Second.Frames

