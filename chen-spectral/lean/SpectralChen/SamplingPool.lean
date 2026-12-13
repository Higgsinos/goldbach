import SpectralChen.PrimeSampling

/-! # Factorizations remaining after an ordered prefix of product d -/

noncomputable section
namespace SpectralChen.Sampling
open Real Filter Wave
open scoped Classical Topology

def pool (n N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m =>
    m.primeFactorsList.Nodup ∧ m.primeFactorsList.length = n+1 ∧
    m.Coprime (N*d) ∧ N ≤ 4*(d*m) ∧ 4*(d*m) ≤ 3*N)

def options (N d : ℕ) := primesTo N d (height N d)

def normFactor (N d : ℕ) := 2 * (d:ℝ) * log N / N

end SpectralChen.Sampling
