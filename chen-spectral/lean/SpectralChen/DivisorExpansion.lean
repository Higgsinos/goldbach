import SpectralChen.Arithmetic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Exact spectral and divisor expressions for the same wave

This module identifies the repeated difference on the logarithmic line
with the Möbius expansion, for arbitrary data at the translated points.
-/

noncomputable section
namespace SpectralChen.Wave

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma len_mul (N : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    len N (a*b) = len N a + len N b := by
  simp only [len, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha : (a:ℝ) ≠ 0)
    (by exact_mod_cast hb : (b:ℝ) ≠ 0), add_div]

theorem diff_powerset (φ : ℝ → ℝ) (N : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hp : ∀ x ∈ l, 0 < x) (u : ℝ) :
    diff φ (l.map (len N)) u =
      ∑ s ∈ l.toFinset.powerset, (-1:ℝ)^s.card * φ (u - len N (∏ p ∈ s, p)) := by
  induction l generalizing u with
  | nil => simp [diff, len]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have ht : ∀ p ∈ l, 0 < p := fun p h => hp p (List.mem_cons_of_mem _ h)
    have hx' : x ∉ l.toFinset := fun h => hx (List.mem_toFinset.mp h)
    rw [List.map_cons, diff, ih hn ht u, ih hn ht (u-len N x), List.toFinset_cons,
        Finset.sum_powerset_insert hx', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hx'' : x ∉ s := fun h => hx' (hsub h)
    have hsp : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h =>
      (ht p (List.mem_toFinset.mp (hsub h))).ne'
    rw [Finset.card_insert_of_notMem hx'', Finset.prod_insert hx'',
        len_mul N (hp x List.mem_cons_self).ne' hsp, pow_succ, sub_add_eq_sub_sub]
    ring

lemma squarefree_subproduct {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [Nat.primeFactors_prod hs] at h

theorem diff_moebius (φ : ℝ → ℝ) (N : ℕ) {m : ℕ} (hm : m ≠ 0) (u : ℝ) :
    diff φ (lengths N m) u = ∑ d ∈ m.divisors, (μ d : ℝ) * φ (u - len N d) := by
  classical
  rw [lengths, diff_powerset φ N _ (List.nodup_dedup _) (fun _ h =>
      Nat.pos_of_mem_primeFactorsList (List.mem_dedup.mp h)),
    List.toFinset_dedup, Nat.toFinset_factors]
  have hpr : ∀ s ∈ m.primeFactors.powerset, ∀ p ∈ s, Nat.Prime p :=
    fun _ hs _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  let ds := m.divisors.filter (fun d => Squarefree d)
  trans ∑ d ∈ ds, (μ d : ℝ) * φ (u - len N d)
  · refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Finset.mem_powerset.mp hs)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hdiv.trans m.prod_primeFactors_dvd, hm⟩, squarefree_subproduct (hpr _ hs)⟩
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm)
    · exact fun s hs => Nat.primeFactors_prod (hpr s hs)
    · exact fun d hd => Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
    · intro s hs
      have hsq := squarefree_subproduct (hpr s hs)
      rw [moebius_apply_of_squarefree hsq,
        ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq,
        cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_prod (hpr s hs)]
      push_cast
      rfl
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hns : ¬Squarefree d := fun h => hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
    simp [moebius_eq_zero_of_not_squarefree hns]

theorem X_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    X (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 :=
  diff_moebius ramp N hm t

theorem Y_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    Y (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 ^ 2 :=
  diff_moebius (fun t => ramp t ^ 2) N hm t

end SpectralChen.Wave
