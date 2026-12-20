import Mathlib
import SpectralChen.Count.GlobalCoverage

/-!
# From a positive weighted row sum to a count of first primes

The partner is either prime or a product of two distinct primes.
The loss in removing the quadratic weight is at most log(N)/4 per
first prime. The identity with the multiplicity count is in OmegaCount.
-/
noncomputable section
namespace SignedReflection
def solution (N : ℕ) := ∃ p : ℕ, p.Prime ∧
  ((∃ q : ℕ, q.Prime ∧ N = p+q) ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p+q*r)

def allEven : Prop := ∀ N : ℕ, 2 < N → Even N → solution N

namespace Packets.High
open SpectralChen.Intervals.Rows

/-- Use the first window throughout. In particular the sum of the two
debits can incorporate a saving at primes dividing this same N. -/
def BoundsAt (N : ℕ) (u v loss cost : ℝ) : Prop :=
  (1-loss) * B .first N u ≤ S .first N u 1 ∧
  debit .first N u v + tripleWeight .first N u v ≤ cost * B .first N u

def halfZ (N : ℕ) := Real.exp (0.089 * Real.log N)
def halfY (N : ℕ) := Real.exp (Real.log N / 3)

end Packets.High

namespace Packets.Early
theorem above {N : ℕ} (h : 21 < Real.log N) : 100000 < N := by
  have hp : 0 < (N : ℝ) := by
    by_cases h0 : N = 0
    · norm_num [h0] at h
    · exact_mod_cast Nat.pos_of_ne_zero h0
  have hm : (100000:ℝ) < Real.exp 21 := by
    rw [show (21:ℝ) = ↑(21:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (100000:ℝ) < 2^21)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 21)
  have ht := hm.trans ((Real.lt_log_iff_exp_lt hp).mp h)
  exact_mod_cast ht
end Packets.Early

namespace Packets.Quantitative
open SpectralChen.Intervals.Rows
open Finset

open scoped Classical in
/-- Each admissible first prime occurs once. -/
def representations (N : ℕ) : Finset ℕ :=
  (range N).filter fun t => t.Prime ∧ ((N-t).Prime ∨
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N-t = q*r)

def Rstar (N : ℕ) : ℕ := (representations N).card

variable {N t : ℕ} {u v : ℝ}

theorem counted (ht : t ∈ rows .first N u) (hg : good (N-t)) :
    t ∈ representations N := by
  classical
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr hlt, hp, ?_⟩
  rcases good_imp hg with h | ⟨q, r, hq, hr, hne, hm⟩
  · exact Or.inl h
  · right
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q, r, hq, hr, h, hm⟩
    · exact ⟨r, q, hr, hq, h, hm.trans (Nat.mul_comm q r)⟩

theorem weight_le (ht : t ∈ rows .first N u) :
    weight .first N t ≤ Real.log N / 4 := by
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp ht
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < t)
    (by exact_mod_cast hlt.le : (t : ℝ) ≤ N)
  have h₀ := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ t)
  simp only [weight]
  linarith only [hlog, mul_nonneg h₀ (sq_nonneg ((t : ℝ)/N - 1/2))]

theorem weight_card (N : ℕ) (u : ℝ) :
    representationWeight .first N u ≤ (Rstar N : ℝ) * (Real.log N / 4) := by
  classical
  let s := (rows .first N u).filter fun t => good (N-t)
  have hsub : s ⊆ representations N := by
    intro t ht
    obtain ⟨hr, hg⟩ := mem_filter.mp ht
    exact counted hr hg
  have hcard : (s.card : ℝ) ≤ Rstar N := by
    unfold Rstar
    exact_mod_cast card_le_card hsub
  rw [representationWeight, ← sum_filter]
  calc
    (∑ t ∈ s, weight .first N t) ≤ ∑ _t ∈ s, Real.log N / 4 :=
      sum_le_sum fun _t ht => weight_le (mem_filter.mp ht).1
    _ = (s.card : ℝ) * (Real.log N / 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.log_natCast_nonneg N)
      (by norm_num))

theorem numerical {n L density count : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hv : 42.28 / 25 ≤ density * L)
    (hw : 0.000970388 * (n * density / 6) ≤ count * (L / 4)) :
    n / (1000 * L^2) < count := by
  apply (div_lt_iff₀ (by positivity : 0 < 1000 * L^2)).mpr
  linarith only [hn, mul_le_mul_of_nonneg_right hw hL.le, mul_le_mul_of_nonneg_left hv hn.le]

end Packets.Quantitative
end SignedReflection
