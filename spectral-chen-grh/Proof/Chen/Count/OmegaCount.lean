import Chen.Count.Quantitative
import Mathlib.Data.Nat.Factors

/-! A prime is counted once, irrespective of how many ways the
complement is presented. The only difference between the restricted
count and the count by multiplicity is a prime square. -/
namespace SignedReflection
open Packets.Quantitative Finset
noncomputable section
open scoped Classical

def omegaLayer (N j : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ (N-p).primeFactorsList.length = j

def Rj (N j : ℕ) := (omegaLayer N j).card

def squarePartners (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧ N-p = q^2

private theorem omega_one {n : ℕ} :
    (2 ≤ n ∧ n.primeFactorsList.length = 1) ↔ n.Prime := by
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hl
    have hq := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    rw [hp,List.prod_singleton] at hq
    exact Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [hp,hq]; simp)
  · intro hp
    exact ⟨hp.two_le,by rw [Nat.primeFactorsList_prime hp]; rfl⟩

private theorem omega_two {n : ℕ} :
    (2 ≤ n ∧ n.primeFactorsList.length = 2) ↔
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q*r := by
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨q,r,he⟩ := List.length_eq_two.mp hl
    refine ⟨q,r,Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [he];simp),
        Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [he];simp),?_⟩
    have ht := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    simpa [he] using ht.symm
  · rintro ⟨q,r,hq,hr,rfl⟩
    have hl := (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
    refine ⟨hq.two_le.trans (Nat.le_mul_of_pos_right q hr.pos),?_⟩
    simpa [Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr] using hl

theorem omega_split (N : ℕ) :
    omegaLayer N 1 ∪ omegaLayer N 2 = representations N ∪ squarePartners N := by
  ext p
  simp only [omegaLayer,representations,squarePartners,mem_union,mem_filter,omega_one,omega_two]
  constructor
  · rintro (⟨hlt,hp,hs⟩|⟨hlt,hp,q,r,hq,hr,hqr⟩)
    · exact Or.inl ⟨hlt,hp,Or.inl hs⟩
    rcases lt_trichotomy q r with h|h|h
    · exact Or.inl ⟨hlt,hp,Or.inr ⟨q,r,hq,hr,h,hqr⟩⟩
    · exact Or.inr ⟨hlt,hp,r,hr,by rw [hqr,h,sq]⟩
    · exact Or.inl ⟨hlt,hp,Or.inr ⟨r,q,hr,hq,h,hqr.trans (Nat.mul_comm q r)⟩⟩
  · rintro (⟨hlt,hp,hs|⟨q,r,hq,hr,_,hqr⟩⟩|⟨hlt,hp,q,hq,hs⟩)
    · exact Or.inl ⟨hlt,hp,hs⟩
    · exact Or.inr ⟨hlt,hp,q,r,hq,hr,hqr⟩
    · exact Or.inr ⟨hlt,hp,q,q,hq,hq,by rw [hs,sq]⟩

theorem square_separate (N : ℕ) : Disjoint (representations N) (squarePartners N) := by
  apply disjoint_left.mpr
  intro p h h'
  obtain ⟨_,_,q,hq,hs⟩ := mem_filter.mp h'
  have h2 := (omega_two.mpr ⟨q,q,hq,hq,hs.trans (sq q)⟩).2
  rcases (mem_filter.mp h).2.2 with hp|⟨a,b,ha,hb,hab,he⟩
  · have h1 := (omega_one.mpr hp).2
    omega
  have ha' : a ∣ q^2 := by rw [←hs,he]; exact dvd_mul_right _ _
  have hb' : b ∣ q^2 := by rw [←hs,he]; exact dvd_mul_left _ _
  have ea := (Nat.prime_dvd_prime_iff_eq ha hq).mp (ha.dvd_of_dvd_pow ha')
  have eb := (Nat.prime_dvd_prime_iff_eq hb hq).mp (hb.dvd_of_dvd_pow hb')
  omega

theorem counts_exact (N : ℕ) :
    Rj N 1 + Rj N 2 = Rstar N + (squarePartners N).card := by
  have hd : Disjoint (omegaLayer N 1) (omegaLayer N 2) := by
    apply disjoint_left.mpr
    intro p hp hq
    have h1 := (mem_filter.mp hp).2.2.2
    have h2 := (mem_filter.mp hq).2.2.2
    omega
  unfold Rj Rstar
  rw [←card_union_of_disjoint hd,omega_split,card_union_of_disjoint (square_separate N)]

#print axioms counts_exact
end
end SignedReflection
