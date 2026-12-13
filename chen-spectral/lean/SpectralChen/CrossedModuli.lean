import SpectralChen.ResidueLimits

/-!
# The second arithmetic kernel

In the bilinear error, the sum over the long divisor stays inside the
absolute value. The modulus band is always the short one.
-/

noncomputable section
namespace SpectralChen.Matrix
open Wave Filter
open scoped Topology

/-- The interval has length N/2, and the density of units is φ(N)/N. -/
def expected (N l q : ℕ) : ℝ :=
  if l.Coprime q then (N.totient : ℝ) / (2 * l * q) else 0

theorem both_zero {N l q : ℕ} (h : ¬l.Coprime q) :
    intersections N l q = 0 ∧ expected N l q = 0 :=
  ⟨Nat.eq_zero_of_not_pos fun hp => h (inter_coprime hp), by simp [expected,h]⟩

def longDiscrepancy (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * ((intersections N l q : ℝ) - expected N l q)

def longPrincipal (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * expected N l q

/-- The normalized version of the four-variable kernel. -/
def doubleKernel (a b : Band) (N : ℕ) := response b (longPrincipal a) N

theorem two_split (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      doubleKernel a b N + response b (longDiscrepancy a) N := by
  rw [by_pair,doubleKernel,response,response,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add,longPrincipal,longDiscrepancy,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The signed sum over coprime moduli is taken before its limit. -/
theorem double_kernel_eq (a b : Band) (N : ℕ) :
    doubleKernel a b N =
      ((N.totient : ℝ)/2 *
        ∑ q ∈ b.mods N, ∑ l ∈ a.mods N,
          if l.Coprime q then a.cf N l * b.cf N q / (l * (q:ℝ)) else 0) / H N := by
  rw [doubleKernel,response,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [longPrincipal, Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold expected
  split <;> ring

/-- This hypothesis concerns a single long band. Its norm includes every
unit modulus q below the fixed short threshold. -/
def Dispersion (a : Band) :=
  Tendsto (normError (longDiscrepancy a)) evenInfinity (𝓝 0)

theorem Dispersion.pair {a b : Band} {z : ℝ} (he : Dispersion a)
    (hb : b.size ≤ 1/2 - gap) (hk : Tendsto (doubleKernel a b) evenInfinity (𝓝 z)) :
    Tendsto (bracket a.weight b.weight) evenInfinity (𝓝 z) := by
  have h := hk.add (response_zero hb he)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun N => (two_split a b N).symm

end SpectralChen.Matrix
