import Chen.Count.DensityMean
import Chen.Count.DensityOdd

/-! A finite Euler product and its first logarithmic moment. Products of
subsets of odd primes are distinct odd integers. At least half their mass
for the weights 1/d lies below the exponential of twice the mean bound. -/
noncomputable section
namespace SignedReflection.Packets.Quantitative.LocalProduct
open Finset Real

private def D (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private lemma D_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < (D s : ℝ) := by
  exact_mod_cast (prod_pos (fun p hp => (hs p hp).pos) : 0 < ∏ p ∈ s, p)

private lemma D_odd {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) :
    Odd (D s) := by
  unfold D
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    rw [prod_insert hn]
    exact (hs p (mem_insert_self _ _)).mul (ih fun q hq => hs q (mem_insert_of_mem hq))

private lemma mass (s : Finset ℕ) :
    ∑ a ∈ s.powerset, (D a : ℝ)⁻¹ = ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  simp only [prod_one_add, D, Nat.cast_prod, prod_inv_distrib]

private lemma moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹) =
      (∑ p ∈ s, log p / (p+1)) * ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s hn ih =>
    have hps : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p (mem_insert_self _ _)).pos
    have hstep :
        (∑ a ∈ s.powerset, log (D (insert p a)) * (D (insert p a) : ℝ)⁻¹) =
          (p:ℝ)⁻¹ * (log p * (∑ a ∈ s.powerset, (D a : ℝ)⁻¹) +
          ∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hpa : p ∉ a := fun h => hn (mem_powerset.mp ha h)
      have hd := D_pos (s := a) fun q hq => hps q (mem_powerset.mp ha hq)
      rw [show D (insert p a) = p * D a from prod_insert hpa, Nat.cast_mul,
        log_mul hp.ne' hd.ne', mul_inv]
      ring
    rw [sum_powerset_insert hn, hstep, mass, ih hps, sum_insert hn, prod_insert hn]
    field_simp
    ring

private lemma low_mass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p)
    (b : ℝ) (hb : 0 ≤ b) :
    (∑ a ∈ s.powerset with log (D a) ≤ b, (D a : ℝ)⁻¹) ≤ 1 + b / 2 := by
  let u := s.powerset.filter (fun a => log (D a) ≤ b)
  have hsub : ∀ a ∈ u, a ⊆ s :=
    fun _ ha => mem_powerset.mp (mem_filter.mp ha).1
  have hprime : ∀ a ∈ u, ∀ p ∈ a, Nat.Prime p :=
    fun a ha p hp => (hs p (hsub a ha hp)).1
  have hinj : Set.InjOn D ↑u := by
    intro a ha c hc h
    have he := congrArg Nat.primeFactors h
    unfold D at he
    rwa [Nat.primeFactors_prod (hprime a ha), Nat.primeFactors_prod (hprime c hc)] at he
  have h := harmonic_odd (u.image D) (exp b) (one_le_exp_iff.mpr hb) (by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact ⟨D_odd (fun p hp => (hs p (hsub a ha hp)).2),
      (log_le_iff_le_exp (D_pos (hprime a ha))).mp (mem_filter.mp ha).2⟩)
  rw [sum_image hinj, log_exp] at h
  exact h

theorem mass_bound (s : Finset ℕ) (t : ℝ) (ht : 4 ≤ t)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ exp t) :
    ∏ p ∈ s, (1 + (p:ℝ)⁻¹) ≤ 2*t+4 := by
  have hmean := mean_bound s t ht fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩
  have hlow := low_mass s (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
    (2*(t+1)) (by linarith)
  have he :
      2*(t+1) * (∑ a ∈ s.powerset, (D a : ℝ)⁻¹) ≤
      2*(t+1) * (∑ a ∈ s.powerset with log (D a) ≤ 2*(t+1), (D a : ℝ)⁻¹) +
      ∑ a ∈ s.powerset, log (D a) * (D a : ℝ)⁻¹ := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    split
    · exact le_add_of_nonneg_right (mul_nonneg (log_natCast_nonneg _) (by positivity))
    · rename_i h
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
  rw [mass, moment s (fun p hp => (hs p hp).1)] at he
  have hpos : 0 < t+1 := by linarith
  have hprod : 0 ≤ ∏ p ∈ s, (1 + (p:ℝ)⁻¹) := prod_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, mul_le_mul_of_nonneg_right hmean hprod,
    mul_le_mul_of_nonneg_left hlow hpos.le]

end SignedReflection.Packets.Quantitative.LocalProduct
