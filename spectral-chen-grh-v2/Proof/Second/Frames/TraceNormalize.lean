import Second.Frames.HalfRectangles
import Second.Frames.TraceLower
import Chen.Estimates.Common.ReciprocalRatio

/-! Finite normalization of the trace. Local factors cancel exactly.
The remaining prime density is bounded at the same logarithmic cutoff. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows
open SignedReflection.Targets

def primeSet (z : ℝ) : Finset ℕ :=
  (range (⌊z⌋₊+1)).filter Nat.Prime

def oddSet (z : ℝ) : Finset ℕ := (primeSet z).erase 2

def smallSet : Finset ℕ :=
  {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}

theorem smallSet_info : ∀ p ∈ smallSet, p.Prime ∧ 3 ≤ p ∧ p ≤ 97 := by
  decide

theorem smallSet_euler : (1.511:ℝ) ≤ traceEuler smallSet := by
  norm_num [smallSet,traceEuler,traceLocal]

theorem prime_density_local {p : ℕ} (hp : 3 ≤ p) :
    1-1/(p:ℝ) = (1-1/((p:ℝ)-1))*(1+traceLocal p) := by
  have h3 : (3:ℝ)≤p := by exact_mod_cast hp
  unfold traceLocal
  field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
  ring

theorem V_one_euler (z : ℝ) (hz : 2 ≤ z) :
    densityProduct (primeSet z) = (1/2)*V 1 z*traceEuler (oddSet z) := by
  have htwo : 2 ∈ primeSet z := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hz)),Nat.prime_two⟩
  have hset : (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ 1) = oddSet z := by
    ext p
    simp only [oddSet,primeSet,mem_filter,mem_erase]
    constructor
    · rintro ⟨hp,hpr,h3,_⟩
      exact ⟨by omega,hp,hpr⟩
    · rintro ⟨hne,hp,hpr⟩
      have h2 := hpr.two_le
      exact ⟨hp,hpr,by omega, by simpa using hpr.ne_one⟩
  unfold densityProduct V traceEuler
  rw [hset,mul_assoc,← prod_mul_distrib]
  have he : (∏ p ∈ oddSet z, (1-1/((p:ℝ)-1))*(1+traceLocal p)) =
      ∏ p ∈ oddSet z, (1-1/(p:ℝ)) := by
    apply prod_congr rfl
    intro p hp
    have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
    exact (prime_density_local (by have h2 := hpr.two_le; have hne := (mem_erase.mp hp).1; omega)).symm
  rw [he, ← prod_erase_mul _ _ htwo]
  unfold oddSet
  norm_num
  ring

theorem density_lower (g : GRH) (Z : ℝ) (hZ : 400 ≤ Z) :
    1 ≤ (1.795*Z)*densityProduct (primeSet (exp Z)) := by
  have hz : 2 ≤ exp Z := by linarith [add_one_le_exp Z]
  have hsmall : smallSet ⊆ oddSet (exp Z) := by
    intro p hp
    obtain ⟨hpr,h3,h97⟩ := smallSet_info p hp
    have hle : (p:ℝ) ≤ exp Z := by
      have h : (p:ℝ) ≤ 97 := by exact_mod_cast h97
      linarith [add_one_le_exp Z]
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),hpr⟩⟩
  have he : (1.511:ℝ) ≤ traceEuler (oddSet (exp Z)) := smallSet_euler.trans (by
    unfold traceEuler
    exact prod_le_prod_of_subset_of_one_le₀ hsmall (fun p hp => by
      have h3 := (smallSet_info p hp).2.1
      linarith [traceLocal_nonneg h3]) (fun p hp _ => by
      have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
      have h3 : 3 ≤ p := by have h2 := hpr.two_le; have hne := (mem_erase.mp hp).1; omega
      linarith [traceLocal_nonneg h3]))
  have hZ' : 0 < Z := by linarith
  have hv : 0.738/Z ≤ V 1 (exp Z) := by
    rw [← SignedReflection.Reciprocal.Clock.v_one (by linarith)]
    exact SignedReflection.Reciprocal.Clock.v_lower g (by linarith)
  have hprod := mul_le_mul hv he (by norm_num : 0≤ (1.511:ℝ))
    (V_pos 1 (exp Z)).le
  rw [V_one_euler (exp Z) hz]
  have hZV := mul_le_mul_of_nonneg_left hprod (by positivity : 0≤ (1.795*Z)/2)
  have hc : 1 ≤ (1.795*Z)/2*(0.738/Z*1.511) := by
    field_simp [hZ'.ne']
    nlinarith
  linarith only [hc,hZV]

end
end Second.Frames


