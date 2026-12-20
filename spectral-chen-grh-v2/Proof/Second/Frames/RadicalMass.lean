import Second.Frames.CoprimeHarmonic
import Mathlib.Algebra.Order.Field.GeomSum

/-! The reciprocal mass of integers with a fixed radical is bounded by
the product of the positive geometric progressions of their prime exponents. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def radicalRange (d : Finset ℕ) (U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun n => n.primeFactors = d

theorem prime_geometric (p U : ℕ) (hp : 2 ≤ p) :
    (∑ k ∈ Icc 1 U, 1/((p:ℝ)^k)) ≤ 1/((p:ℝ)-1) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  have he : (Icc 1 U : Finset ℕ) = Ico 1 (U+1) := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  rw [he]
  have hh := geom_sum_Ico_le_of_lt_one (m := 1) (n := U+1)
    (show 0 ≤ (p:ℝ)⁻¹ by positivity)
    (show (p:ℝ)⁻¹ < 1 by rw [inv_lt_one₀ hp']; linarith)
  simp only [inv_pow, one_div, pow_one] at hh ⊢
  refine hh.trans_eq ?_
  have hh' : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp [hp'.ne',hh']

theorem radical_geometric {d : Finset ℕ} {U : ℕ} (hd : ∀ p ∈ d, p.Prime) :
    (∑ n ∈ radicalRange d U, 1/(n:ℝ)) ≤ ∏ p ∈ d, 1/((p:ℝ)-1) := by
  let S := radicalRange d U
  let T := Fintype.piFinset (fun _ : d => Icc 1 U)
  let F (n : ℕ) (p : d) := n.factorization p.val
  have hmap : S.image F ⊆ T := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hh,hfactor⟩ := mem_filter.mp hn
    obtain ⟨hnpos,hnU⟩ := mem_Icc.mp hh
    apply Fintype.mem_piFinset.mpr
    intro p
    have hp : p.val ∈ n.primeFactors := hfactor ▸ p.property
    have hpos : 1 ≤ n.factorization p.val := by
      have hne : n.factorization p.val ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    exact mem_Icc.mpr ⟨hpos,(Nat.factorization_lt p.val (by omega)).le.trans hnU⟩
  have hprod (n : ℕ) (hn : n ∈ S) : (∏ p : d, p.val ^ F n p) = n := by
    obtain ⟨hh,hfactor⟩ := mem_filter.mp hn
    have hn' : n ≠ 0 := by have h := (mem_Icc.mp hh).1; omega
    change (∏ p : d, (fun q : ℕ => q ^ n.factorization q) p.val) = n
    rw [prod_coe_sort d (fun p : ℕ => p^n.factorization p), ← hfactor]
    exact (n.prod_primeFactors_pow_factorization hn').symm
  have hinj : Set.InjOn F ↑S := by
    intro n hn m hm he
    rw [← hprod n hn, ← hprod m hm, he]
  have hval (n : ℕ) (hn : n ∈ S) : 1/(n:ℝ) ≤ ∏ p : d, 1/((p.val:ℝ)^F n p) := by
    have h := congrArg (fun n : ℕ => (n:ℝ)) (hprod n hn)
    push_cast at h
    apply le_of_eq
    calc
      _ = (∏ _ : d, (1:ℝ))/(∏ p : d, (p.val:ℝ)^F n p) := by rw [prod_const_one,h]
      _ = _ := by rw [prod_div_distrib]
  have h := sum_le_sum_of_injOn (f := fun n : ℕ => 1/(n:ℝ))
    (g := fun a : d → ℕ => ∏ p : d, 1/((p.val:ℝ)^a p))
    F hinj hmap hval (fun a ha _ => prod_nonneg (fun p _ => by positivity))
  refine h.trans ?_
  unfold T
  rw [sum_prod_piFinset (Icc 1 U) (fun (p : d) (a : ℕ) => 1/((p.val:ℝ)^a)), ← prod_coe_sort d (fun p : ℕ => 1/((p:ℝ)-1))]
  apply prod_le_prod₀
  · intro p _
    exact sum_nonneg fun k hk => by positivity
  · intro p _
    exact prime_geometric p.val U (hd p.val p.property).two_le

end
end Second.Frames


