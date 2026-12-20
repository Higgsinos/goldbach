import Second.Rows.Marks
import Mathlib.Data.Finset.Prod

/-! For the two residue classes modulo three, opposite nonzero modes
have squared alternating entry exactly one. The pair mass is the product
of the counts in the two disjoint classes. -/
noncomputable section
namespace Second.Rows

open Finset
open scoped Classical

def residueOne (P : Finset ℕ) : Finset ℕ := P.filter fun q => q % 3 = 1
def residueTwo (P : Finset ℕ) : Finset ℕ := P.filter fun q => q % 3 = 2

def crossNat (P : Finset ℕ) : ℕ := (residueOne P).card*(residueTwo P).card
def crossMass (P : Finset ℕ) : ℝ := crossNat P

theorem residue_disjoint (P : Finset ℕ) : Disjoint (residueOne P) (residueTwo P) := by
  apply disjoint_left.mpr
  intro q hq hr
  have h := (mem_filter.mp hq).2
  have h' := (mem_filter.mp hr).2
  omega

theorem cross_count_bound (P : Finset ℕ) :
    (residueOne P).card + (residueTwo P).card ≤ P.card := by
  rw [← card_union_of_disjoint (residue_disjoint P)]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem crossMass_bound (P : Finset ℕ) {d : ℕ} (hd : P.card ≤ d) :
    crossMass P ≤ (d:ℝ)^2/4 := by
  have hh := (cross_count_bound P).trans hd
  have hc : ((residueOne P).card:ℝ)+(residueTwo P).card ≤ d := by exact_mod_cast hh
  have ha : 0 ≤ ((residueOne P).card:ℝ)+(residueTwo P).card := by positivity
  have hp := pow_le_pow_left₀ ha hc 2
  unfold crossMass crossNat
  push_cast
  nlinarith only [hp,sq_nonneg (((residueOne P).card:ℝ)-(residueTwo P).card)]

theorem crossMass_small (P : Finset ℕ) (h : P.card ≤ 1) : crossMass P = 0 := by
  have h' := (cross_count_bound P).trans h
  have he : (residueOne P).card = 0 ∨ (residueTwo P).card = 0 := by omega
  rcases he with he|he <;> simp [crossMass,crossNat,he]

theorem crossMass_two (P : Finset ℕ) (h : P.card ≤ 2) :
    crossMass P = 0 ∨ crossMass P = 1 := by
  have h' := crossMass_bound P h
  norm_num at h'
  have hh : crossNat P ≤ 1 := by unfold crossMass at h'; exact_mod_cast h'
  have he : crossNat P = 0 ∨ crossNat P = 1 := by omega
  rcases he with he|he <;> simp [crossMass,he]

/-- The low-range rank-two spectrum is realized by its single squared
pair on each assigned interval, with zero mass on unassigned coordinates. -/
def residueMode {m : ℕ} {Z M Y θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ bandC m Z M) (hPB : PB ⊆ bandB m M Y)
    (hdim : ellC m Z M + ellB m M Y ≤ 18) : ModeRow m Z M Y θ where
  indices := {0}
  freqSq := fun _ => crossMass PC
  mass_nonneg := fun _ _ => by unfold crossMass; positivity
  capC := by
    have hPC' : PC.card ≤ 18 := (card_le_card hPC).trans (by unfold ellC at hdim; omega)
    have hD := crossMass_bound PC hPC'
    norm_num at hD
    have hd : deltaSq θ ≤ 8/15000 := by
      unfold deltaSq
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have hδ := (parameter_bounds ht (by linarith : θ ≤ 11/5000)).2.2.1
    have hD' : 0 ≤ crossMass PC := by unfold crossMass; positivity
    simp only [pairMass,sum_singleton]
    have h := mul_le_mul hd hD hD' (by norm_num)
    linarith
  smallC := by
    intro h
    simp only [pairMass,sum_singleton]
    exact crossMass_small PC ((card_le_card hPC).trans h)
  pairC := by
    intro h
    simp only [pairMass,sum_singleton]
    exact (crossMass_bound PC ((card_le_card hPC).trans h.le)).trans (by norm_num)
  massB := crossMass PB
  massB_nonneg := by unfold crossMass; positivity
  capB := by
    have hPB' : PB.card ≤ 18 := (card_le_card hPB).trans (by unfold ellB at hdim; omega)
    have hD := crossMass_bound PB hPB'
    norm_num at hD
    have he : epsilonSq θ ≤ 1/14999 := by
      unfold epsilonSq
      apply (div_le_iff₀ (by linarith)).2
      linarith
    have hD' : 0 ≤ crossMass PB := by unfold crossMass; positivity
    have h := mul_le_mul he hD hD' (by norm_num)
    linarith
  massB_bound := by
    have hPB' : PB.card ≤ 18 := (card_le_card hPB).trans (by unfold ellB at hdim; omega)
    have hh := crossMass_bound PB hPB'
    norm_num at hh
    exact hh
  smallB := fun h => crossMass_small PB ((card_le_card hPB).trans h)
  pairB := fun h => crossMass_two PB ((card_le_card hPB).trans h.le)

theorem residueMode_C {m : ℕ} {Z M Y θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ bandC m Z M) (hPB : PB ⊆ bandB m M Y)
    (hdim : ellC m Z M + ellB m M Y ≤ 18) :
    (residueMode ht hu PC PB hPC hPB hdim).DC = crossMass PC := by
  simp [residueMode,ModeRow.DC,pairMass]

theorem residueMode_B {m : ℕ} {Z M Y θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/15000)
    (PC PB : Finset ℕ) (hPC : PC ⊆ bandC m Z M) (hPB : PB ⊆ bandB m M Y)
    (hdim : ellC m Z M + ellB m M Y ≤ 18) :
    (residueMode ht hu PC PB hPC hPB hdim).DB = crossMass PB := rfl

def crossSignal (P : Finset ℕ) (m : ℕ) : ℝ := crossMass (P.filter fun q => q ∣ m)

theorem crossSignal_expansion (P : Finset ℕ) (m : ℕ) (hp : ∀ q ∈ P, q.Prime) :
    crossSignal P m = ∑ q ∈ residueOne P, ∑ r ∈ residueTwo P,
      if q*r ∣ m then (1:ℝ) else 0 := by
  classical
  have hs :
      residueOne (P.filter fun q => q ∣ m) ×ˢ residueTwo (P.filter fun q => q ∣ m) =
      (residueOne P ×ˢ residueTwo P).filter fun p => p.1*p.2 ∣ m := by
    ext p
    simp only [residueOne,residueTwo,mem_product,mem_filter]
    constructor
    · rintro ⟨⟨⟨hq,hdq⟩,h1⟩,⟨⟨hr,hdr⟩,h2⟩⟩
      have hne : p.1 ≠ p.2 := by
        intro he
        rw [he] at h1
        omega
      exact ⟨⟨⟨hq,h1⟩,⟨hr,h2⟩⟩,((Nat.coprime_primes (hp _ hq) (hp _ hr)).mpr hne).mul_dvd_of_dvd_of_dvd hdq hdr⟩
    · rintro ⟨⟨⟨hq,h1⟩,⟨hr,h2⟩⟩,hd⟩
      exact ⟨⟨⟨hq,dvd_trans (dvd_mul_right _ _) hd⟩,h1⟩,⟨⟨hr,dvd_trans (dvd_mul_left _ _) hd⟩,h2⟩⟩
  unfold crossSignal crossMass crossNat
  rw [← card_product,hs,card_eq_sum_ones,Nat.cast_sum]
  simp only [sum_filter,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_product]

theorem crossSignal_swap (P : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) (hp : ∀ q ∈ P, q.Prime) :
    ∑ t ∈ sample N, weight N t*f t*crossSignal P (N-t) =
      ∑ q ∈ residueOne P, ∑ r ∈ residueTwo P, progression N f (q*r) := by
  simp only [crossSignal_expansion _ _ hp, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  unfold progression
  apply sum_congr rfl
  intro t ht
  split <;> ring

theorem crossSignal_lower {b : ℝ} (P : Finset ℕ) (N : ℕ) (f a : ℕ → ℝ)
    (hp : ∀ q ∈ P, q.Prime)
    (hl : ∀ q ∈ residueOne P, ∀ r ∈ residueTwo P, b*(a q*a r) ≤ progression N f (q*r)) :
    b*(∑ q ∈ residueOne P, a q)*(∑ r ∈ residueTwo P, a r) ≤
      ∑ t ∈ sample N, weight N t*f t*crossSignal P (N-t) := by
  rw [crossSignal_swap P N f hp]
  calc
    _ = ∑ q ∈ residueOne P, (b*a q)*(∑ r ∈ residueTwo P,a r) := by
      rw [← sum_mul, ← mul_sum]
    _ = ∑ q ∈ residueOne P, ∑ r ∈ residueTwo P, b*(a q*a r) := by
      simp only [mul_sum,mul_assoc]
    _ ≤ _ := sum_le_sum fun q hq => sum_le_sum fun r hr => hl q hq r hr

end Second.Rows

