import SpectralChen.LargeSieveMultiplicative

/-!
# Dyadic bilinear sums over primitive characters

The two coefficient arrays are arbitrary. In particular one may insert
the coprimality restrictions for a fixed multiple of the conductor and
any separated phases from Fourier inversion before using the estimate.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Real

def weightedEnergy (s : Finset ℕ) (b : ℕ → ℂ) (d : ℕ+) : ℝ :=
  ((d:ℕ):ℝ) / (d:ℕ).totient * ∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s b χ‖^2

theorem weightedEnergy_nonneg (s : Finset ℕ) (b : ℕ → ℂ) (d : ℕ+) :
    0 ≤ weightedEnergy s b d := by
  unfold weightedEnergy
  positivity

theorem conductor_weight {R l : ℕ} (hl : 0 < l) (d : ℕ+) (hd : R ≤ (d:ℕ)) :
    (R:ℝ) * l.totient / (l*(d:ℕ)).totient ≤ ((d:ℕ):ℝ) / (d:ℕ).totient := by
  have hp : 0 < ((d:ℕ).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr d.pos
  have hq : 0 < ((l*(d:ℕ)).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl d.pos)
  rw [div_le_div_iff₀ hq hp, mul_assoc]
  exact_mod_cast Nat.mul_le_mul hd (Nat.totient_super_multiplicative l (d:ℕ))

theorem paired_energy {R l : ℕ} (hl : 0 < l) (d : ℕ+) (hd : R ≤ (d:ℕ))
    (s t : Finset ℕ) (a b : ℕ → ℂ) :
    ((R:ℝ) * l.totient) *
      ((∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s a χ * twisted t b χ‖) /
        (l*(d:ℕ)).totient) ≤
    √(weightedEnergy s a d) * √(weightedEnergy t b d) := by
  let w := ((d:ℕ):ℝ) / (d:ℕ).totient
  have hw : 0 ≤ w := by unfold w; positivity
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (primitiveChars (d:ℕ))
    (fun χ => ‖twisted s a χ‖) (fun χ => ‖twisted t b χ‖)
  simp only [norm_mul]
  rw [← mul_div_assoc, mul_comm ((R:ℝ) * l.totient), mul_div_assoc, mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (conductor_weight hl d hd)
    (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  apply (mul_le_mul_of_nonneg_left hc hw).trans_eq
  unfold weightedEnergy
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hw]

/-- The weight contains the actual modulus `l*d`, with no coprimality
hypothesis between its factors. -/
theorem bilinear {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) :
    (∑ d ∈ T, (∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s a χ * twisted t b χ‖) /
        (l*(d:ℕ)).totient) ≤
    (√(((2*(R:ℝ))^2 + 4*π*M) * ∑ n ∈ s, ‖a n‖^2) *
     √(((2*(R:ℝ))^2 + 4*π*K) * ∑ n ∈ t, ‖b n‖^2)) /
      ((R:ℝ) * l.totient) := by
  have hp : 0 < (R:ℝ) * l.totient := by
    exact_mod_cast Nat.mul_pos hR (Nat.totient_pos.mpr hl)
  have ha := multiplicative (by omega : 0 < 2 * R) (fun d hd => (hT d hd).2) s a hM hs
  have hb := multiplicative (by omega : 0 < 2 * R) (fun d hd => (hT d hd).2) t b hK ht
  push_cast at ha hb
  rw [le_div_iff₀ hp, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun d hd => paired_energy hl d (hT d hd).1 s t a b)).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le T (weightedEnergy_nonneg s a)
    (weightedEnergy_nonneg t b)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end SpectralChen.LargeSieve
