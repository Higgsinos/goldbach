import SpectralChen.MellinKernel
import SpectralChen.MellinMertens

/-! # Bounds on the complete vertical lines, with arbitrary deleted primes -/
noncomputable section
namespace SpectralChen.Mellin.Kernel
open Filter
open scoped Topology

lemma prod_norm {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, ‖f i-1‖) := by
  have h := s.norm_prod_one_add_sub_one_le (fun i => f i - 1)
  simp only [add_sub_cancel] at h
  have ht := norm_sub_norm_le (∏ i ∈ s, f i) (1:ℂ)
  rw [norm_one] at ht
  linarith

def tailConstant := Real.exp (∑' p, major p)

theorem tail_norm {k : Kernel} (h : k.Valid) (skipPrime : ℕ → Prop) :
    ‖k.tail skipPrime‖ ≤ tailConstant := by
  apply le_of_tendsto (Tendsto.norm (term_multipliable h skipPrime).hasProd)
  filter_upwards with s
  apply (prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => term_bound h skipPrime p).trans
    (major_summable.sum_le_tsum s (by intros; unfold major; positivity)))

lemma part_norm {k : Kernel} (h : k.Valid) (N : ℕ) :
    ‖k.part N‖ ≤ Real.exp (256*(∑ p ∈ N.primeFactors, 1/(p:ℝ))) := by
  apply (prod_norm N.primeFactors _).trans
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have ht := (Nat.prime_of_mem_primeFactors hp).two_le
  apply (excluded_delta h ht).trans
  apply le_trans (mul_le_mul_of_nonneg_left (weight_bound h ht) (by positivity))
  exact le_of_eq (by ring)

def lineBound (N : ℕ) :=
  Real.exp (256/Real.log 2) * (2*Real.log (Real.log N))^768

theorem part_vertical : ∀ᶠ N : ℕ in atTop, ∀ k : Kernel, k.Valid →
    ‖k.part N‖ ≤ lineBound N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reciprocal_sum_bound,ht.eventually (eventually_gt_atTop 1)] with N hn hN
  intro k hk
  change 1 < Real.log N at hN
  have h : 0 < 2*Real.log (Real.log N) := mul_pos (by norm_num) (Real.log_pos hN)
  apply (part_norm hk N).trans
  apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (by norm_num)))
  rw [lineBound,show 256*(3*Real.log (2*Real.log (Real.log N))+1/Real.log 2) =
    256/Real.log 2+(768:ℕ)*Real.log (2*Real.log (Real.log N)) by push_cast; ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log h]

theorem residue_vertical : ∀ᶠ N : ℕ in atTop, ∀ k : Kernel, k.Valid →
    ‖k.residue N‖ ≤ lineBound N * tailConstant := by
  filter_upwards [part_vertical] with N hN
  intro k hk
  rw [residue,norm_mul]
  exact mul_le_mul (hN k hk) (tail_norm hk _) (norm_nonneg _)
    ((norm_nonneg _).trans (hN k hk))

end SpectralChen.Mellin.Kernel
