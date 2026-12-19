import SpectralChen.Count.FactorCount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise estimates and the weighted count on a single sample. -/
noncomputable section
namespace SpectralChen.Intervals
open Finset

/-- The lower step and the two choices for the upper step.
The shifted estimates use a smaller capacity at the preceding cutoff. -/
theorem step {s i D U V W : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i)
    (hd : D ≤ s) (hu : s ≤ U) (hv : V ≤ s) (hw : s ≤ W) :
    D - i*W ≤ s*(1-i) ∧ s*(1-i) ≤ U - i*V ∧ s*(1-i) ≤ U := by
  have h₁ := mul_le_mul_of_nonneg_left hw hi
  have h₂ := mul_le_mul_of_nonneg_left hv hi
  have h₃ := mul_nonneg hi hs
  constructor
  · linarith only [hd,h₁]
  constructor
  · linarith only [hu,h₂]
  · linarith only [hu,h₃]

/-- A compensating term permits an independently truncated first bin. -/
theorem compensate {s t D U P J : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ P) (hj : 0 ≤ J)
    (hd : D ≤ s) (hu : s ≤ U) (ht : P-J ≤ t) (ht' : t ≤ P) :
    D*P-U*J ≤ s*t ∧ s*t ≤ U*P := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hd hp, mul_le_mul_of_nonneg_right hu hj,
      mul_le_mul_of_nonneg_left ht hs]
  · exact (mul_le_mul_of_nonneg_left ht' hs).trans (mul_le_mul_of_nonneg_right hu hp)

/-- Deleting a prime from a signed conductor sum pairs two coefficients.
Here a and b include their character multiplicities and spectral weights. -/
theorem delete_pair {x y a b v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hb : v*a ≤ b) :
    v*a*|x-y| ≤ a*|x| + b*|y| := by
  calc
    _ ≤ v*a*(|x|+|y|) := mul_le_mul_of_nonneg_left (abs_sub x y) (mul_nonneg hv ha)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hv') (abs_nonneg x))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg y))

/-- Number of prime factors at or below the medium cutoff, with multiplicity. -/
def medium (y : ℝ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => if (p : ℝ) ≤ y then medium y rest + 1 else medium y rest

private theorem lower_product {z y : ℝ} (hz : 1 ≤ z) (hy : z ≤ y)
    (l : List ℕ) (hr : ∀ p ∈ l, z ≤ (p : ℝ)) :
    medium y l ≤ l.length ∧
    z ^ medium y l * y ^ (l.length - medium y l) ≤ (l.prod : ℝ) := by
  have hz0 : 0 ≤ z := by linarith
  have hy0 : 0 ≤ y := hz0.trans hy
  induction l with
  | nil => simp [medium]
  | cons p l ih =>
    obtain ⟨hl,hp⟩ := ih (fun q h => hr q (by simp [h]))
    have hs := hr p (by simp)
    simp only [medium, List.length_cons, List.prod_cons, Nat.cast_mul]
    split
    · refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_add_right, pow_succ]
      calc
        _ = z*(z^medium y l * y^(l.length-medium y l)) := by ring
        _ ≤ _ := mul_le_mul hs hp (by positivity) (by positivity)
    · rename_i h
      refine ⟨by omega, ?_⟩
      rw [show l.length + 1 - medium y l = l.length - medium y l + 1 by omega, pow_succ]
      calc
        _ = y*(z^medium y l * y^(l.length-medium y l)) := by ring
        _ ≤ _ := mul_le_mul (le_of_not_ge h) hp (by positivity) (by positivity)

/-- The reflected complement cannot have four factors and fewer than
two medium factors when all its factors exceed the lower cutoff. -/
theorem four_factors {m : ℕ} {z y : ℝ} (hz : 1 ≤ z) (hy : z ≤ y)
    (hm : 1 < m) (hcut : (m : ℝ) < z * y^3)
    (hr : ∀ p ∈ m.primeFactorsList, z ≤ (p : ℝ))
    (hl : 4 ≤ m.primeFactorsList.length) : 2 ≤ medium y m.primeFactorsList := by
  obtain ⟨_,hp⟩ := lower_product hz hy _ hr
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hp
  have hy1 := hz.trans hy
  by_contra! h
  apply hcut.not_ge
  refine le_trans ?_ hp
  by_cases h0 : medium y m.primeFactorsList = 0
  · rw [h0, pow_zero, one_mul, Nat.sub_zero]
    calc
      _ ≤ y*y^3 := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = y^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy1 hl
  · rw [show medium y m.primeFactorsList = 1 by omega, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)

/-- Sample after the exact small-prime test. Costs use twice the units of the
row coefficient. A single medium prime costs one and a square costs two.
A squarefree triple with one medium prime needs one further unit. -/
structure Sample (N : ℕ) where
  rows : Finset ℕ
  wt : ℕ → ℝ
  ordinary : ℕ → ℕ
  extra : ℕ → ℕ
  primes : ∀ t ∈ rows, t.Prime ∧ t < N
  wt_nonneg : ∀ t ∈ rows, 0 ≤ wt t
  z : ℝ
  y : ℝ
  cutoffs : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3
  rough : ∀ t ∈ rows, 2 ≤ extra t ∨
    (1 < N-t ∧ ∀ p ∈ (N-t).primeFactorsList, z ≤ (p : ℝ))
  marked : ∀ t ∈ rows, ordinary t + extra t < 2 →
    medium y (N-t).primeFactorsList ≤ ordinary t
  triples : ∀ t ∈ rows, (N-t).primeFactorsList.length = 3 → 2 ≤ ordinary t + extra t

namespace Sample
variable {N : ℕ} (s : Sample N)

def mass := ∑ t ∈ s.rows, s.wt t
def debit := ∑ t ∈ s.rows, s.wt t * s.ordinary t / 2
def charge := ∑ t ∈ s.rows, s.wt t * s.extra t / 2

theorem represents (h : s.debit + s.charge < s.mass) : Represents N := by
  by_contra hn
  apply h.not_ge
  unfold mass debit charge
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hbad : ¬Partner (N-t) := fun hm =>
    hn ⟨t, (s.primes t ht).1, (s.primes t ht).2, hm⟩
  have hi : 2 ≤ s.ordinary t + s.extra t := by
    by_contra! hlow
    obtain hh | ⟨hm,hr⟩ := s.rough t ht
    · omega
    rw [partner_iff_length hm] at hbad
    have hthree := s.triples t ht
    have hfour : 4 ≤ (N-t).primeFactorsList.length := by omega
    obtain ⟨hz,hy,hsize⟩ := s.cutoffs
    have ht0 := (s.primes t ht).1.pos
    have hcut : ((N-t : ℕ) : ℝ) < s.z*s.y^3 :=
      lt_of_lt_of_le (by exact_mod_cast (show N-t < N by omega)) hsize
    have hmany := four_factors hz hy hm hcut hr hfour
    have hmark := s.marked t ht hlow
    omega
  have hr : (2 : ℝ) ≤ (s.ordinary t : ℝ) + s.extra t := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left hr (s.wt_nonneg t ht)]

end Sample
end SpectralChen.Intervals
