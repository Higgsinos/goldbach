import SpectralChen.DivisorParseval

/-!
# A tree bound for moving intervals

The prefix decomposition adds at most one complete left child at each
depth. Two prefixes suffice for an arbitrary interval. The tree sum
contains every node once, including the root.
-/

noncomputable section
namespace SpectralChen.LargeSieve
open Finset DirichletCharacter
open scoped Classical

def treeSum (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, a => f a (a+1)
  | k+1, a => f a (a+2^(k+1)) + treeSum f k a + treeSum f k (a+2^k)

theorem tree_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) (k a : ℕ) :
    0 ≤ treeSum f k a := by
  induction k generalizing a with
  | zero => exact hf _ _
  | succ k ih => rw [treeSum]; exact add_nonneg (add_nonneg (hf _ _) (ih _)) (ih _)

theorem tree_root {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) (k a : ℕ) :
    f a (a+2^k) ≤ treeSum f k a := by
  cases k with
  | zero => simp [treeSum]
  | succ k =>
    rw [treeSum]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (tree_nonneg hf _ _))
      (tree_nonneg hf _ _)

def Consecutive (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → F i j + F j k = F i k

def energy (F : ℕ → ℕ → ℂ) (i j : ℕ) : ℝ := ‖F i j‖ ^ 2

theorem energy_nonneg (F : ℕ → ℕ → ℂ) (i j : ℕ) : 0 ≤ energy F i j := sq_nonneg _

private theorem norm_pair {x y : ℂ} {L R t : ℝ} (ht : 0 < t)
    (hx : ‖x‖^2 ≤ L) (hy : ‖y‖^2 ≤ t * R) :
    ‖x+y‖^2 ≤ (t+1)*(L+R) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [sq_nonneg (t * ‖x‖ - ‖y‖),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ t*(t+1) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ t+1 by positivity)]

theorem tree_prefix {F : ℕ → ℕ → ℂ} (hf : Consecutive F) (k a n : ℕ)
    (ha : a ≤ n) (hn : n ≤ a+2^k) :
    energy F a n ≤ ((k:ℝ)+1)*treeSum (energy F) k a := by
  induction k generalizing a n with
  | zero =>
    rw [pow_zero] at hn
    rcases ha.eq_or_lt with h|h
    · have he := hf a a a le_rfl le_rfl
      have h0 : F a a = 0 := add_left_cancel (he.trans (add_zero _).symm)
      subst n
      simpa [energy, h0] using tree_nonneg (energy_nonneg F) 0 a
    · have : n = a+1 := by omega
      simp [this, treeSum]
  | succ k ih =>
    rw [treeSum, Nat.cast_succ]
    have hleft := tree_nonneg (energy_nonneg F) k a
    have hright := tree_nonneg (energy_nonneg F) k (a+2^k)
    have hroot := energy_nonneg F a (a+2^(k+1))
    by_cases h : n ≤ a+2^k
    · exact (ih a n ha h).trans (mul_le_mul (by linarith) (by linarith)
        hleft (by positivity))
    · rw [pow_succ] at hn
      have h' : a+2^k ≤ n := by omega
      have h'' := ih (a+2^k) n h' (by omega)
      unfold energy at h'' ⊢
      rw [← hf a (a+2^k) n (by omega) h']
      apply le_trans (norm_pair (by positivity : (0:ℝ) < k+1)
        (tree_root (energy_nonneg F) k a) h'')
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (le_add_of_nonneg_left hroot) _) (by positivity)

theorem tree_interval {F : ℕ → ℕ → ℂ} (hf : Consecutive F) (k a m n : ℕ)
    (ha : a ≤ m) (hm : m ≤ n) (hn : n ≤ a+2^k) :
    energy F m n ≤ 4*((k:ℝ)+1)*treeSum (energy F) k a := by
  have h₁ := tree_prefix hf k a n (ha.trans hm) hn
  have h₂ := tree_prefix hf k a m ha (hm.trans hn)
  have he : F m n = F a n - F a m := (eq_sub_iff_add_eq.mpr (by
    rw [add_comm, hf a m n ha hm]))
  unfold energy at h₁ h₂ ⊢
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [h₁, h₂, sq_nonneg (‖F a m‖ - ‖F a n‖)]

theorem tree_compare {f g : ℕ → ℕ → ℝ} (k a : ℕ)
    (hfg : ∀ i j, a ≤ i → i < j → j ≤ a + 2^k → f i j ≤ g i j) :
    treeSum f k a ≤ treeSum g k a := by
  induction k generalizing a with
  | zero => simpa [treeSum] using hfg a (a+1) le_rfl (by omega) (by simp)
  | succ k ih =>
    rw [treeSum, treeSum]
    refine add_le_add (add_le_add (hfg _ _ le_rfl (by simp) le_rfl) ?_) ?_
    · apply ih
      intro i j ha hij hj
      apply hfg i j ha hij
      rw [pow_succ]
      omega
    · apply ih
      intro i j ha hij hj
      apply hfg i j (by omega) hij
      rw [pow_succ]
      omega

theorem tree_sum_comm {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) (k a : ℕ) :
    (∑ i ∈ s, treeSum (f i) k a) = treeSum (fun x y => ∑ i ∈ s, f i x y) k a := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => simp only [treeSum, sum_add_distrib, ih]

theorem tree_scale (c : ℝ) (f : ℕ → ℕ → ℝ) (k a : ℕ) :
    treeSum (fun x y => c * f x y) k a = c * treeSum f k a := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => simp only [treeSum, ih, mul_add]

theorem tree_lengths (k a : ℕ) :
    treeSum (fun i j => (j:ℝ)-i) k a = (k+1:ℝ)*2^k := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih => rw [treeSum, ih, ih]; push_cast; rw [pow_succ]; ring

/-- Uniform interval combination. The bound on a common interval may
include a sum over moduli as well as a sum over the divisor variable. -/
theorem tree_consolidation {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℂ)
    (hf : ∀ i ∈ s, Consecutive (F i)) (k a : ℕ) (m n : ι → ℕ)
    (hm : ∀ i ∈ s, a ≤ m i ∧ m i ≤ n i ∧ n i ≤ a+2^k)
    (C : ℝ) (hc : ∀ x y, a ≤ x → x < y → y ≤ a+2^k →
      ∑ i ∈ s, energy (F i) x y ≤ C*((y:ℝ)-x)) :
    ∑ i ∈ s, energy (F i) (m i) (n i) ≤ 4*((k:ℝ)+1)^2 * C * 2^k := by
  calc
    _ ≤ ∑ i ∈ s, 4*((k:ℝ)+1) * treeSum (energy (F i)) k a := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ha,hmi,hni⟩ := hm i hi
      exact tree_interval (hf i hi) _ _ _ _ ha hmi hni
    _ = 4*((k:ℝ)+1) * treeSum (fun x y => ∑ i ∈ s, energy (F i) x y) k a := by
      rw [← mul_sum, tree_sum_comm s (fun i => energy (F i))]
    _ ≤ 4*((k:ℝ)+1) * treeSum (fun x y => C*((y:ℝ)-x)) k a :=
      mul_le_mul_of_nonneg_left (tree_compare k a hc) (by positivity)
    _ = _ := by rw [tree_scale C (fun i j => (j:ℝ)-i), tree_lengths]; ring

variable {q : ℕ} [NeZero q]

def blockKernel (q N : ℕ) (C : Finset ℕ) (d i j : ℕ) : ℂ :=
  divisorValue (conductorBlock q C) N (quotientCoeff N (Ico i j)) d

def blockMoment (q N : ℕ) (C : Finset ℕ) (i j : ℕ) : ℝ :=
  ∑ r ∈ q.divisors.attach, if r.val ∈ C then
    ∑ ξ ∈ primitiveChars r.val, ‖primitiveQuotient N (q/r.val) (Ico i j) ξ‖^2 else 0

theorem dParseval_moving (N D k a : ℕ) (C : Finset ℕ) (m n : ℕ → ℕ)
    (hm : ∀ d ∈ Ico D (2*D), d.Coprime q →
      a ≤ m d ∧ m d ≤ n d ∧ n d ≤ a+2^k) :
    ∑ d ∈ Ico D (2*D) with d.Coprime q, ‖blockKernel q N C d (m d) (n d)‖^2 ≤
      4*((k:ℝ)+1)*((1+(D:ℝ)/q)/q.totient) * treeSum (blockMoment q N C) k a := by
  let S := (Ico D (2*D)).filter (fun d : ℕ => d.Coprime q)
  let F := blockKernel q N C
  have hF (d : ℕ) : Consecutive (F d) := fun _ _ _ h₁ h₂ =>
    divisor_additive _ _ _ h₁ h₂
  let U := (1+(D:ℝ)/q)/q.totient
  have hc : treeSum (fun i j => ∑ d ∈ S, energy (F d) i j) k a ≤
      treeSum (fun i j => U * blockMoment q N C i j) k a := by
    exact tree_compare k a (fun i j _ _ _ => dParseval_quotient N D (Ico i j) C)
  rw [tree_scale] at hc
  calc
    _ ≤ ∑ d ∈ S, 4*((k:ℝ)+1) * treeSum (energy (F d)) k a := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hq⟩ := mem_filter.mp hd
      obtain ⟨ha,hm',hn⟩ := hm d hd hq
      exact tree_interval (hF d) _ _ _ _ ha hm' hn
    _ ≤ _ := by
      rw [← mul_sum, tree_sum_comm S (fun d => energy (F d)), mul_assoc (4*((k:ℝ)+1))]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

end SpectralChen.LargeSieve
