import SpectralChen.Transfer.GlobalResolventHead
import Chen.Estimates.Common.FinitePrimeCover

/-! The ordinary signed rows, with either a prime, a square or no
mark. Only powers of 2 remain in the prefix price. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep
open SpectralChen.Intervals.Rows.Quadratic (eta)
open SignedReflection.Packets.FinitePrime
open SignedReflection.Targets

def primePrice (w H : ℝ) : Price := fun I k =>
  6 * 1.00001 * 2^I.length * (eta * (H/2) + 0.601) * exp (-(k*w))

variable {N q b : ℕ} {z key w H t : ℝ} {P J I : List ℕ} {U : Bounds}

theorem prime_improve (B : Base N q b z P) (G : GRH)
    (ht : t ≤ log N / 2) (hr : log N ≤ H) (he : P ++ seven = J ++ I)
    (hc : Covers (data N q z key P) 1 t w J I U) :
    Covers (data N q z key P) 1 t w J I (cut w (primePrice w H) I U) := by
  intro A ha hact k hk
  have hu := hc A ha hact k hk
  unfold cut
  split
  · rename_i hl
    have hh := B.price G he ha ht hr le_rfl hl hk
    have hm : raw I.length H (log I.prod) (k*w) ≤ primePrice w H I k := by
      unfold raw primePrice
      have hη : 0 ≤ eta := by unfold eta; norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith only [hl]) hη) le_rfl) (by positivity))
        (exp_pos _).le
    exact ⟨le_min hu.1 ((le_abs_self _).trans (hh.trans hm)),
      le_min hu.2 ((neg_le_abs _).trans (hh.trans hm))⟩
  · exact hu

theorem prime_head (B : Base N q b z P) (G : GRH)
    (ht : t ≤ log N / 2) (hr : log N ≤ H) (he : P ++ seven = J ++ I)
    (hmin : 6 ≤ log N * v (P ++ seven))
    (hh : Head 1.0005 w H (2*H) (primePrice w H) I U) :
    Covers (data N q z key P) 1 t w J I U := by
  have hcap := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  exact hh.covers hcap.coeff (by linarith only [hr,ht]) he hcap.odd hcap.cap_bound
    (prime_seed hcap hr) (fun he hc => prime_improve B G ht hr he hc)

end SpectralChen.Resolvent.Finite
#print axioms SpectralChen.Resolvent.Finite.prime_head
