import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalization of the reflected pair measure

Comparison with a telescoping product gives a uniform positive lower bound.
The prime product is defined by the actual decreasing sequence of partial products.
-/

noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

/-- The index `i` refers to the candidate odd prime `i+3`. -/
def baseFactor (i : ℕ) : ℝ :=
  if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else 1

def initialProduct (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, baseFactor i

lemma baseFactor_bounds (i : ℕ) :
    1 - 1 / ((i:ℝ)+2)^2 ≤ baseFactor i ∧ baseFactor i ≤ 1 := by
  have h : 0 ≤ 1 / ((i:ℝ)+2)^2 := by positivity
  unfold baseFactor
  split <;> constructor <;> linarith

lemma initialProduct_step (n : ℕ) :
    initialProduct (n+1) = initialProduct n * baseFactor n := by
  simp only [initialProduct, Finset.prod_range_succ]

/-- Removing the indices with composite `i+3` can only enlarge the product. -/
theorem initialProduct_lower (n : ℕ) :
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ initialProduct n := by
  induction n with
  | zero => norm_num [initialProduct]
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := by positivity
    have h₁ : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h₂ : (0:ℝ) < (n:ℝ)+2 := by positivity
    have h₃ : 0 ≤ 1 - 1 / ((n:ℝ)+2)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity : 0 < ((n:ℝ)+2)^2)]
      nlinarith
    rw [initialProduct_step, Nat.cast_succ]
    calc
      _ = ((n:ℝ)+2)/(2*((n:ℝ)+1)) * (1 - 1 / ((n:ℝ)+2)^2) := by
        rw [show (n:ℝ) + 1 + 1 = (n:ℝ) + 2 by ring]
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih (baseFactor_bounds n).1 h₃
        (le_trans (by positivity) ih)

theorem initialProduct_half (n : ℕ) : 1/2 ≤ initialProduct n := by
  refine le_trans ?_ (initialProduct_lower n)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem initialProduct_antitone : Antitone initialProduct := by
  apply antitone_nat_of_succ_le
  intro n
  rw [initialProduct_step]
  exact mul_le_of_le_one_right (le_trans (by norm_num) (initialProduct_half n))
    (baseFactor_bounds n).2

def primeProduct : ℝ := ⨅ n : ℕ, initialProduct n

theorem primeProduct_limit : Tendsto initialProduct atTop (𝓝 primeProduct) := by
  exact tendsto_atTop_ciInf initialProduct_antitone
    ⟨1/2, by rintro _ ⟨n, rfl⟩; exact initialProduct_half n⟩

theorem primeProduct_lower : 1/2 ≤ primeProduct :=
  le_ciInf initialProduct_half

def localCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

theorem localCorrection_lower (N : ℕ) : 1 ≤ localCorrection N := by
  apply Finset.one_le_prod₀
  intro p hp
  have hl : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

/-- Includes the local factor at two. -/
def singularSeries (N : ℕ) : ℝ := 2 * primeProduct * localCorrection N

theorem singularSeries_lower (N : ℕ) : 1 ≤ singularSeries N := by
  exact one_le_mul_of_one_le_of_one_le (by linarith [primeProduct_lower])
    (localCorrection_lower N)

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N :=
  lt_of_lt_of_le zero_lt_one (singularSeries_lower N)

end SpectralChen
