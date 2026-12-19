import SpectralChen.Characters.GlobalCharacterSigned
import SpectralChen.Characters.GlobalCharacterRectangle

/-!
# The combined conductor coefficients of the quadratic and linear tests

A monomial on a squarefree modulus `d` has coefficient `(-1)^ω(d)`
provided the number of selected tail primes does not exceed the cutoff.
After passing to characters its coefficient has an additional denominator
`φ(d)`. All moduli inducing the same character are summed here.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {Q f d : ℕ}

def localWeight (p : ℕ) : ℂ := (-1 : ℂ) / ((p : ℂ) - 1)

def monomial (T : Finset ℕ) (k d : ℕ) : ℂ :=
  if (d.primeFactors ∩ T).card ≤ k then (-1:ℂ) ^ d.primeFactors.card else 0

theorem monomial_ratio (h : Squarefree d) (T : Finset ℕ) (k : ℕ) :
    monomial T k d / (d.totient : ℂ) =
      if (d.primeFactors ∩ T).card ≤ k then ∏ p ∈ d.primeFactors, localWeight p else 0 := by
  unfold monomial
  split
  · rw [squarefree_totient h, Nat.cast_prod]
    have he : (∏ p ∈ d.primeFactors, ((p-1:ℕ) : ℂ)) =
        ∏ p ∈ d.primeFactors, ((p:ℂ)-1) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [he]
    simp only [localWeight,prod_div_distrib,prod_const]
  · exact zero_div _

theorem signed_coefficient (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    Rectangle.coefficient Q.divisors (monomial T k) f =
      forced localWeight Q.primeFactors T f.primeFactors k := by
  have hs (s : Finset ℕ) (hs : s ⊆ Q.primeFactors) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (hs hp)
  have hv {n d : ℕ} (hn : Squarefree n) (hd : d ≠ 0) :
      n ∣ d ↔ n.primeFactors ⊆ d.primeFactors := by
    rw [← Nat.prod_primeFactors_dvd_iff hd, Nat.prod_primeFactors_of_squarefree hn]
  rw [Rectangle.coefficient,sum_filter,forced,sum_filter]
  symm
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ ht => hs _ (mem_powerset.mp ht)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s ht
    have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)).trans
      Q.prod_primeFactors_dvd
    have hd' := h.squarefree_of_dvd hd
    simp only [monomial_ratio hd', hv (h.squarefree_of_dvd hf) hd'.ne_zero, hs s (mem_powerset.mp ht)]
    split_ifs <;> tauto

theorem evaluation (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    Rectangle.coefficient Q.divisors (monomial T k) f =
      if (f.primeFactors ∩ T).card ≤ k then
        (∏ p ∈ f.primeFactors, localWeight p) *
        ((∏ p ∈ (Q.primeFactors \ f.primeFactors) \ T, (1+localWeight p)) *
        truncated localWeight ((Q.primeFactors \ f.primeFactors) ∩ T)
          (k-(f.primeFactors ∩ T).card)) else 0 := by
  rw [signed_coefficient h hf]
  split
  · next hk =>
      rw [extract localWeight (Nat.primeFactors_mono hf h.ne_zero) hk,split]
  · next hk =>
      apply sum_eq_zero
      intro S hS
      obtain ⟨hf',hc⟩ := (mem_filter.mp hS).2
      exact (hk ((card_le_card (inter_subset_inter hf' (Subset.refl T))).trans hc)).elim

theorem truncated_zero (g : ℕ → ℂ) (R : Finset ℕ) : truncated g R 0 = 1 := by
  have he : R.powerset.filter (fun S => S.card ≤ 0) = {∅} := by
    ext S
    simp
    rintro rfl
    exact empty_subset _
  rw [truncated,he,sum_singleton,prod_empty]

theorem truncated_succ (g : ℕ → ℂ) (R : Finset ℕ) (k : ℕ) :
    truncated g R (k+1) = truncated g R k + ∑ S ∈ R.powersetCard (k+1), ∏ p ∈ S, g p := by
  have he : R.powerset.filter (fun S => S.card ≤ k+1) =
      (R.powerset.filter (fun S => S.card ≤ k)) ∪ R.powersetCard (k+1) := by
    ext S
    simp only [mem_union,mem_powersetCard,mem_filter,mem_powerset]
    grind
  have hd : Disjoint (R.powerset.filter (fun S => S.card ≤ k)) (R.powersetCard (k+1)) := by
    apply disjoint_left.mpr
    intro S h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_powersetCard.mp h₂).2
    omega
  rw [truncated,he,sum_union hd,truncated]

theorem truncated_one (g : ℕ → ℂ) (R : Finset ℕ) :
    truncated g R 1 = 1 + ∑ p ∈ R, g p := by
  rw [truncated_succ g R 0,truncated_zero]
  congr 1
  symm
  refine sum_bij (fun p _ => {p}) ?_ ?_ ?_ ?_
  · intro p hp
    simp [mem_powersetCard,hp]
  · exact fun _ _ _ _ he => singleton_inj.mp he
  · intro A hA
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨p,rfl⟩ := card_eq_one.mp hc
    exact ⟨p,hs (mem_singleton_self _),rfl⟩
  · simp

theorem truncated_two (g : ℕ → ℂ) (R : Finset ℕ) :
    truncated g R 2 = 1 + (∑ p ∈ R, g p) + ∑ S ∈ R.powersetCard 2, ∏ p ∈ S, g p := by
  rw [truncated_succ g R 1,truncated_one]

end SpectralChen.Intervals.Fourier.Signed
