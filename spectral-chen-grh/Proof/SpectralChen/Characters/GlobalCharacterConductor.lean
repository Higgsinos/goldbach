import SpectralChen.Characters.GlobalCharacterMoment
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Decomposition by primitive conductor

The full character sum splits into disjoint packets indexed by conductors.
For a squarefree modulus their cardinalities are products of the local
nonprincipal character counts.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {n d : ℕ}

def primitives (n : ℕ) : Finset (DirichletCharacter ℂ n) := univ.filter IsPrimitive

def packet (n d : ℕ) : Finset (DirichletCharacter ℂ n) := univ.filter (fun χ => χ.conductor = d)

theorem packet_sum [NeZero n] {M : Type*} [AddCommMonoid M] (hd : d ∣ n)
    (F : DirichletCharacter ℂ n → M) :
    (∑ χ ∈ packet n d, F χ) =
      ∑ ξ ∈ primitives d, F (changeLevel hd ξ) := by
  symm
  apply sum_bij (fun ξ _ => changeLevel hd ξ)
  · intro ξ hξ
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    exact mem_filter.mpr ⟨mem_univ _,(conductor_changeLevel ..).trans hp⟩
  · exact fun _ _ _ _ he => changeLevel_injective hd he
  · intro χ hχ
    have he := (mem_filter.mp hχ).2
    subst d
    exact ⟨χ.primitiveCharacter,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  · exact fun _ _ => rfl

theorem packet_decomposition [NeZero n] {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ n → M) :
    (∑ χ, F χ) = ∑ d ∈ n.divisors, ∑ χ ∈ packet n d, F χ := by
  unfold packet
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  have he : χ.conductor ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  simp [he]

theorem primitives_sum [NeZero n] :
    ∑ d ∈ n.divisors, (primitives d).card = n.totient := by
  have h := packet_decomposition (n := n) (fun _ => (1 : ℕ))
  rw [sum_const, card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at h
  rw [h]
  refine sum_congr rfl fun d hd => ?_
  rw [packet_sum (Nat.dvd_of_mem_divisors hd)]
  simp

theorem squarefree_product (h : Squarefree n) {R : Type*} [CommSemiring R] (g : ℕ → R) :
    (∏ p ∈ n.primeFactors, (1 + g p)) =
      ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, g p := by
  rw [prod_one_add]
  have hs (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans n.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s ht
    rw [hs s ht]

theorem squarefree_totient (h : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree h,
    Nat.div_self (Nat.pos_of_ne_zero h.ne_zero), one_mul]

theorem primitives_card (h : Squarefree n) :
    (primitives n).card = ∏ p ∈ n.primeFactors, (p-2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have : NeZero n := ⟨h.ne_zero⟩
    have h₀ : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,h.ne_zero⟩
    have he : (∑ d ∈ n.divisors, (primitives d).card) =
        ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, (p-2) := by
      rw [primitives_sum, squarefree_totient h, ← squarefree_product h (fun p => p-2)]
      refine prod_congr rfl fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hm : (∑ d ∈ n.divisors.erase n, (primitives d).card) =
        ∑ d ∈ n.divisors.erase n, ∏ p ∈ d.primeFactors, (p-2) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hne,hdiv⟩ := mem_erase.mp hd
      have hd' := Nat.dvd_of_mem_divisors hdiv
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd') hne)
        (h.squarefree_of_dvd hd')
    rw [← add_sum_erase _ _ h₀, ← add_sum_erase _ (fun d => ∏ p ∈ d.primeFactors, (p-2)) h₀,
      hm] at he
    exact Nat.add_right_cancel he


def survival (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) - 1))

theorem primitives_density (h : Squarefree n) :
    ((primitives n).card : ℝ) = (n.totient : ℝ) * survival n := by
  rw [primitives_card h, squarefree_totient h, Nat.cast_prod, Nat.cast_prod, survival,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast h₂
  rw [Nat.cast_sub h₂, Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  have h₀ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem survival_nonneg (h : Squarefree n) : 0 ≤ survival n := by
  have hφ : 0 < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h.ne_zero)
  apply nonneg_of_mul_nonneg_right _ hφ
  rw [← primitives_density h]
  positivity


/-- The coefficient is combined before taking its norm. The primitive fraction
then enters with exponent one half, from the character second moment. -/
theorem primitive_bound [NeZero n] (hn : Odd n) (hsq : Squarefree n)
    {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (N : ℕ) (c : ℂ) (R : DirichletCharacter ℂ n → ℂ)
    {v : ℝ} (hR : ∀ χ ∈ primitives n, ‖R χ‖ ≤ v) :
    ‖c * ∑ χ ∈ primitives n, conj (χ N) * R χ ^ 2 * twist s w χ‖ ≤
      (n.totient : ℝ) * ‖c‖ * Real.sqrt (survival n) *
        Real.sqrt (mass s + spacing s D / n) * v ^ 2 := by
  have h := weighted_subset_bound hn hs hd hw (primitives n)
    (fun χ => conj (χ N)) R (show (0:ℝ) ≤ 1 by norm_num)
    (fun χ _ => by rw [Complex.norm_conj]; exact χ.norm_le_one _) hR
  rw [primitives_density hsq, mul_right_comm (n.totient : ℝ), ← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq ?_
  ring

end SpectralChen.Intervals.Fourier
