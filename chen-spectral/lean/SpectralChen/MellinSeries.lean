import SpectralChen.MellinNormalize
import SpectralChen.MellinKernel

/-! # Prime-product representation of the singular series -/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

lemma finite_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∈ s then f p else 1) (∏ p ∈ s, f p) := by
  let g (p : ℕ) := if p ∈ s then f p else 1
  have hg : HasProd g (∏ p ∈ s, g p) :=
    hasProd_prod_of_ne_finset_one (by intro p hp; simp [g,hp])
  have he : ∏ p ∈ s, g p = ∏ p ∈ s, f p :=
    Finset.prod_congr rfl (by intro p hp; simp [g,hp])
  rw [he] at hg
  have hn : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → g p = 1 := by
    intro p hp
    exact ite_eq_right (fun h => hp ⟨⟨p,hs p h⟩,rfl⟩)
  exact (Subtype.val_injective.hasProd_iff hn).mpr hg

theorem primes_of_modulus {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∣ N then f p else 1)
      (∏ p ∈ N.primeFactors, f p) := by
  apply (finite_primes N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) f).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma base_multipliable : Multipliable (fun i => (baseFactor i : ℂ)) := by
  have hs : Summable (fun i : ℕ => 1 / ((i:ℝ)+2)^2) := by
    simpa using (summable_nat_add_iff 2).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  have h : Summable (fun i => ‖(baseFactor i : ℂ)-1‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (baseFactor_bounds i).2)]
    linarith [(baseFactor_bounds i).1]
  simpa using multipliable_one_add_of_summable h

def oddBase (p : ℕ) : ℂ :=
  if p.Prime ∧ 2 < p then base (1/p) else 1

theorem oddBase_prod :
    HasProd (fun p : Nat.Primes => oddBase p) (primeProduct : ℂ) := by
  have hi : HasProd (fun i => (baseFactor i : ℂ)) (primeProduct : ℂ) := by
    rw [base_multipliable.hasProd_iff_tendsto_nat]
    simpa [initialProduct] using primeProduct_limit.ofReal
  have hf : HasProd (oddBase ∘ (fun i => i+3)) (primeProduct : ℂ) := by
    apply hi.congr_fun
    intro i
    by_cases hp : (i+3).Prime
    · simpa [oddBase,hp] using base_index i hp
    · simp [oddBase,hp,baseFactor]
  have hn : ∀ p, p ∉ Set.range (fun i : ℕ => i+3) → oddBase p = 1 := by
    intro p hp
    have h : ¬2 < p := fun ht => hp ⟨p-3,by dsimp; omega⟩
    simp [oddBase,h]
  have hh := (show Function.Injective (fun i : ℕ => i+3) from
    fun _ _ h => Nat.add_right_cancel h).hasProd_iff hn |>.mp hf
  have hnp : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → oddBase p = 1 := by
    intro p hp
    simp [oddBase,show ¬p.Prime from fun h => hp ⟨⟨p,h⟩,rfl⟩]
  exact (Subtype.val_injective.hasProd_iff hnp).mpr hh

theorem correction_product (N : ℕ) (hN : N ≠ 0) :
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ N ∧ 2 < p.val then ((p:ℂ)-1)/((p:ℂ)-2) else 1)
      (localCorrection N : ℂ) := by
  unfold localCorrection
  push_cast
  apply (finite_primes _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p => ((p:ℂ)-1)/((p:ℂ)-2))).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma odd_correction {p : ℕ} (hp : 2 < p) :
    base (1/p) * (((p:ℂ)-1)/((p:ℂ)-2)) = (1-((1/p:ℝ):ℂ))⁻¹ := by
  have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 1 by omega))
  have h2 : (p:ℂ)-2 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 2 by omega))
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [base_value hp]
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
  field_simp
  ring

def seriesFactor (N : ℕ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then (1-((1/(p:ℝ):ℝ):ℂ))⁻¹ else base (1/(p:ℝ))

theorem series_product {N : ℕ} (hN : N ≠ 0) (he : 2 ∣ N) :
    HasProd (seriesFactor N) (singularSeries N : ℂ) := by
  have ht : HasProd (fun p : Nat.Primes => if p.val = 2 then (2:ℂ) else 1) 2 := by
    simpa using finite_primes {2} (by simp [Nat.prime_two]) (fun _ => (2:ℂ))
  unfold singularSeries
  push_cast
  apply ((ht.mul oddBase_prod).mul (correction_product N hN)).congr_fun
  intro p
  have hp := p.prop
  have hp' := hp.two_le
  rcases hp'.eq_or_lt with hh|hh
  · norm_num [seriesFactor,oddBase,← hh,he]
  · simp only [oddBase,seriesFactor,hp,hh,and_true,hh.ne',ite_false,ite_true,one_mul]
    split
    · exact (odd_correction hh).symm
    · simp

end SpectralChen.Mellin
