import SpectralChen.SingleModulus
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The two one-dimensional prime distributions

The internal mark uses log p / p. At the last factor the law counts
primes in the central interval with equal weights. We exclude the prime
divisors of both N and the already chosen product d.
-/

noncomputable section
namespace SpectralChen.Sampling
open Filter Real Wave
open scoped Topology Classical

def height (N d : ℕ) := (N:ℝ)/d
def width (N d : ℕ) := log (height N d) / log N

def primesTo (N d : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p.Coprime (N*d))
def bias (p : ℕ) := log p / p
def accum (N d : ℕ) (X : ℝ) := ∑ p ∈ primesTo N d X, bias p

def lastPrimes (N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p =>
    p.Prime ∧ p.Coprime (N*d) ∧ N ≤ 4*(d*p) ∧ 4*(d*p) ≤ 3*N)
def lastWeight (N d : ℕ) := 2*(d:ℝ)*log N/N * (lastPrimes N d).card

/-- The limits are required along varying residual intervals. -/
structure Scale (d : ℕ → ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  valid : ∀ᶠ N : ℕ in atTop, 1 ≤ d N ∧ d N ≤ N
  limit : Tendsto (fun N => width N (d N)) atTop (𝓝 z)

structure PrimeLimits : Prop where
  cdf : ∀ {d : ℕ → ℕ} {z : ℝ}, Scale d z → ∀ t : ℝ, 0 < t →
    Tendsto (fun N => accum N (d N) ((height N (d N))^t) / log N) atTop (𝓝 (z*t))
  last : ∀ {d : ℕ → ℕ} {z : ℝ}, Scale d z →
    Tendsto (fun N => lastWeight N (d N)) atTop (𝓝 z⁻¹)

end SpectralChen.Sampling
