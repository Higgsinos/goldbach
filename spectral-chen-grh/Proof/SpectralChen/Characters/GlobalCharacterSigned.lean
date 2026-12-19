import SpectralChen.Characters.GlobalCharacterConductor

/-!
# Signed coefficients of the finite projections

The head is expanded without restriction and the tail to a prescribed
order. Forcing the conductor before performing the two sums retains
the cancellations in the principal, singleton and pair coefficients.
-/

noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset
open scoped Classical

namespace Signed

variable {F Q T : Finset ℕ} {k : ℕ}

def truncated (g : ℕ → ℂ) (R : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ R.powerset with S.card ≤ k, ∏ p ∈ S, g p

def constrained (g : ℕ → ℂ) (Q T : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ Q.powerset with (S ∩ T).card ≤ k, ∏ p ∈ S, g p

theorem split (g : ℕ → ℂ) (Q T : Finset ℕ) (k : ℕ) :
    constrained g Q T k =
      (∏ p ∈ Q \ T, (1+g p)) * truncated g (Q ∩ T) k := by
  rw [constrained,prod_one_add,truncated,sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun S _ => (S \ T, S ∩ T)) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h,hc⟩ := mem_filter.mp hS
    have hh := mem_powerset.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hh (Subset.refl _)),
      mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_inter hh (Subset.refl _)),hc⟩⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    have he : (A ∪ B) ∩ T = B := by
      ext p
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.elim (fun h₁ => ((mem_sdiff.mp (ha' h₁)).2 h.2).elim) id,
        fun h₁ => ⟨Or.inr h₁,(mem_inter.mp (hb' h₁)).2⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      (ha'.trans sdiff_subset) (hb'.trans inter_subset_left)),?_⟩
    exact he.symm ▸ hc
  · exact fun _ _ => sdiff_union_inter _ _
  · rintro ⟨A,B⟩ h
    have ha := mem_powerset.mp (mem_product.mp h).1
    have hb := mem_powerset.mp (mem_filter.mp (mem_product.mp h).2).1
    apply Prod.ext
    · ext p
      change p ∈ (A ∪ B) \ T ↔ p ∈ A
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.elim id (fun h₁ => (h.2 (mem_inter.mp (hb h₁)).2).elim),
        fun h₁ => ⟨Or.inl h₁,(mem_sdiff.mp (ha h₁)).2⟩⟩
    · ext p
      change p ∈ (A ∪ B) ∩ T ↔ p ∈ B
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.elim (fun h₁ => ((mem_sdiff.mp (ha h₁)).2 h.2).elim) id,
        fun h₁ => ⟨Or.inr h₁,(mem_inter.mp (hb h₁)).2⟩⟩
  · intro S _
    simpa only [sdiff_union_inter] using
      (prod_union (disjoint_sdiff_inter S T) (f := g))

def forced (g : ℕ → ℂ) (Q T F : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ Q.powerset with F ⊆ S ∧ (S ∩ T).card ≤ k, ∏ p ∈ S, g p

theorem extract (g : ℕ → ℂ) (h : F ⊆ Q) (hk : (F ∩ T).card ≤ k) :
    forced g Q T F k = (∏ p ∈ F, g p) *
      constrained g (Q \ F) T (k - (F ∩ T).card) := by
  rw [forced,constrained,mul_sum]
  have hc (A : Finset ℕ) (ha : Disjoint F A) :
      ((F ∪ A) ∩ T).card = (F ∩ T).card + (A ∩ T).card := by
    have he : (F ∪ A) ∩ T = F ∩ T ∪ A ∩ T := by
      ext p
      simp only [mem_inter,mem_union]
      tauto
    rw [he,card_union_of_disjoint (ha.mono inter_subset_left inter_subset_left)]
  symm
  refine sum_bij' (fun A _ => F ∪ A) (fun S _ => S \ F) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨ha,hk'⟩ := mem_filter.mp ha
    have hd := mem_powerset.mp ha
    have hj : Disjoint F A := disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp (hd ha)).2 hp
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h (hd.trans sdiff_subset)),
      subset_union_left, by rw [hc _ hj]; omega⟩
  · intro S hs
    obtain ⟨hs,hf,hk'⟩ := mem_filter.mp hs
    have h₁ := hc (S \ F) (disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp ha).2 hp)
    rw [union_sdiff_of_subset hf] at h₁
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hs)
      (Subset.refl _)),by omega⟩
  · intro A ha
    have h₁ := mem_powerset.mp (mem_filter.mp ha).1
    ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,(mem_sdiff.mp (h₁ h)).2⟩⟩
  · exact fun _ hs => union_sdiff_of_subset (mem_filter.mp hs).2.1
  · intro A ha
    have h₁ := mem_powerset.mp (mem_filter.mp ha).1
    exact (prod_union (disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp (h₁ ha)).2 hp)).symm

end Signed
end SpectralChen.Intervals.Fourier
