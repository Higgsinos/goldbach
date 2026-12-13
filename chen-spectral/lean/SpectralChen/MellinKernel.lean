import SpectralChen.MellinPhase
import SpectralChen.MellinDivisors
import Mathlib.Analysis.Normed.Ring.InfiniteProd

/-!
# Uniform convergence of the normalized residue products

The excluded primes are handled by a moving sum over the prime factors
of N. The other factors are dominated by a summable bound independently
of the set of primes omitted, which may vary with N.
-/
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

inductive Kernel where
  | single (u v : ℂ)
  | double (u v z w : ℂ)

namespace Kernel

def Valid : Kernel → Prop
  | single u v => 0 ≤ u.re ∧ 0 ≤ v.re
  | double u v z w => 0 ≤ u.re ∧ 0 ≤ v.re ∧ 0 ≤ z.re ∧ 0 ≤ w.re

def Small (L : ℝ) : Kernel → Prop
  | single u v => Central L u ∧ Central L v
  | double u v z w => Central L u ∧ Central L v ∧ Central L z ∧ Central L w

variable {k : Kernel} {L : ℝ} {p : ℕ}

lemma Small.valid (h : k.Small L) : k.Valid := by
  cases k with
  | single u v => exact ⟨h.1.1,h.2.1⟩
  | double u v z w => exact ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩

def weight (p : ℕ) : Kernel → ℝ
  | single u v => ‖S (phase p u) (phase p v)‖
  | double u v z w => ‖S (phase p u) (phase p v)‖ + ‖S (phase p z) (phase p w)‖

def away (p : ℕ) : Kernel → ℂ
  | single u v => R₁ (1/p) (phase p u) (phase p v)
  | double u v z w => R₂ (1/p) (phase p u) (phase p v) (phase p z) (phase p w)

def excluded (p : ℕ) : Kernel → ℂ
  | single u v => A (1/p) (phase p u) (phase p v)
  | double u v z w => A (1/p) (phase p u) (phase p v) * A (1/p) (phase p z) (phase p w)

lemma weight_bound (h : k.Valid) (hp : 2 ≤ p) : k.weight p ≤ 8 := by
  cases k with
  | single u v => exact (phase_local hp h.1 h.2).S_bound.trans (by norm_num)
  | double u v z w =>
    exact (add_le_add (phase_local hp h.1 h.2.1).S_bound
      (phase_local hp h.2.2.1 h.2.2.2).S_bound).trans (by norm_num)

lemma weight_center (h : k.Small L) (hL : 0 < L) (p : ℕ) :
    k.weight p ≤ 32 * Real.log p ^ 2 / L := by
  cases k with
  | single u v => exact (center_S p hL h.1 h.2).trans (by gcongr; norm_num)
  | double u v z w =>
    exact (add_le_add (center_S p hL h.1 h.2.1)
      (center_S p hL h.2.2.1 h.2.2.2)).trans (by apply le_of_eq; ring)

lemma away_delta (h : k.Valid) (hp : 2 < p) :
    ‖k.away p - 1‖ ≤ 352*(1/(p:ℝ))^2*k.weight p := by
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  cases k with
  | single u v =>
    apply ((phase_local hp.le h.1 h.2).R₁_delta ht).trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp.le h.1 h.2.1).R₂_delta
      (phase_local hp.le h.2.2.1 h.2.2.2) ht

lemma excluded_delta (h : k.Valid) (hp : 2 ≤ p) :
    ‖k.excluded p - 1‖ ≤ 32*(1/(p:ℝ))*k.weight p := by
  cases k with
  | single u v =>
    apply (phase_local hp h.1 h.2).A_delta.trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp h.1 h.2.1).AA_delta
      (phase_local hp h.2.2.1 h.2.2.2)

def part (k : Kernel) (N : ℕ) := ∏ p ∈ N.primeFactors, k.excluded p

theorem part_bound {N : ℕ} (hN : 1 < N) (h : k.Small (Real.log N)) :
    ‖k.part N - 1‖ ≤ Real.exp (1024*cost N)-1 := by
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hb := N.primeFactors.norm_prod_one_add_sub_one_le (fun p => k.excluded p-1)
  simp only [add_sub_cancel] at hb
  apply hb.trans
  refine sub_le_sub ?_ le_rfl
  apply Real.exp_le_exp.mpr
  rw [cost,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  apply (excluded_delta h.valid (Nat.prime_of_mem_primeFactors hp).two_le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
  exact le_of_eq (by ring)

theorem part_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).part (N i)) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun i => Real.exp (1024*cost (N i)) - 1) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hN.eventually (eventually_gt_atTop 1),h] with i hi hk
    exact part_bound hi hk
  · simpa using (((cost_limit.comp hN).const_mul 1024).rexp.sub_const 1)

def term (k : Kernel) (skipPrime : ℕ → Prop) (p : Nat.Primes) : ℂ := by
  classical
  exact if 2 < p.val ∧ ¬ skipPrime p then k.away p else 1

def major (p : Nat.Primes) : ℝ := 2816 * (1/(p:ℝ)^2)

lemma major_summable : Summable major := by
  exact ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num) |>.comp_injective
    (i := fun p : Nat.Primes => p.val) Subtype.val_injective).mul_left 2816

lemma term_bound (h : k.Valid) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ major p := by
  unfold term major
  split
  · rename_i hp
    apply (away_delta h hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_bound h hp.1.le) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

lemma term_center (h : k.Small L) (hL : 0 < L) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ (352*(1/(p:ℝ))^2*32*Real.log p^2)/L := by
  unfold term
  split
  · rename_i hp
    apply (away_delta h.valid hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

def tail (k : Kernel) (skipPrime : ℕ → Prop) := ∏' p, k.term skipPrime p

theorem term_multipliable (h : k.Valid) (skipPrime : ℕ → Prop) : Multipliable (k.term skipPrime) := by
  have hs := major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound h skipPrime)
  simpa using multipliable_one_add_of_summable hs

theorem tail_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {L : ι → ℝ}
    (hL : Tendsto L l atTop) (h : ∀ᶠ i in l, (K i).Small (L i)) (skipPrime : ι → ℕ → Prop) :
    Tendsto (fun i => (K i).tail (skipPrime i)) l (𝓝 1) := by
  have hc (p : Nat.Primes) : Tendsto (fun i => (K i).term (skipPrime i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => (352*(1/(p:ℝ))^2*32*Real.log p^2)/L i) (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [h,hL.eventually (eventually_gt_atTop 0)] with i hi hl
      exact term_center hi hl (skipPrime i) p
    · exact tendsto_const_nhds.div_atTop hL
  have hb := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => (K i).term (skipPrime i) p - 1) (g := fun _ => 0)
    major_summable hc (h.mono fun i hi => term_bound hi.valid (skipPrime i))
  simpa [tail] using hb

def residue (k : Kernel) (N : ℕ) := k.part N * k.tail (fun p => p ∣ N)

theorem residue_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).residue (N i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  simpa [residue] using
    (part_limit hN h).mul (tail_limit hl h (fun i p => p ∣ N i))

end Kernel
end SpectralChen.Mellin
