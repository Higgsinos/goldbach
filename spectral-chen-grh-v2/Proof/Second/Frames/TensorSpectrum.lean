import Second.Frames.ArithmeticSpectrum

/-! Product character expansion at the union of the two column supports.
The local principal coefficient vanishes at every singly occurring prime. -/

open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section

abbrev Family (d e : Finset ℕ) :=
  ∀ p : (d ∪ e : Finset ℕ), DirichletCharacter ℂ p.val

def tensorCoeff (d e : Finset ℕ) (N : ℕ) (χ : Family d e) : ℂ :=
  ∏ p : (d ∪ e : Finset ℕ),
    if p.val ∈ d ∩ e then squareCoeff p.val N (χ p)
    else firstCoeff p.val N (χ p)

def tensorEval (d e : Finset ℕ) (χ : Family d e) (n : ℕ) : ℂ :=
  ∏ p : (d ∪ e : Finset ℕ), χ p n

def tensorPrincipal (d e : Finset ℕ) : Family d e := fun _ => 1

def singleWeight (d e : Finset ℕ) : ℝ :=
  colH ((d ∪ e).filter (fun p => p ∉ d ∩ e))

theorem tensor_principal_coeff (d e : Finset ℕ) (N : ℕ) :
    tensorCoeff d e N (tensorPrincipal d e) = if d=e then 1 else 0 := by
  unfold tensorCoeff tensorPrincipal
  by_cases hd : d=e
  · subst e
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro p _
    have hp : p.val ∈ d := by simpa using p.property
    simp [hp, squareCoeff]
  · rw [ite_eq_right hd]
    have hnm : ∃ p ∈ d ∪ e, p ∉ d ∩ e := by
      by_contra hh
      apply hd
      ext p
      push Not at hh
      exact ⟨fun hp => (mem_inter.mp (hh p (mem_union_left e hp))).2,
        fun hp => (mem_inter.mp (hh p (mem_union_right d hp))).1⟩
    obtain ⟨p,hp,hni⟩ := hnm
    refine prod_eq_zero (mem_univ ⟨p,hp⟩) ?_
    simp [hni, firstCoeff]

private theorem union_prime_unit {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) {p : ℕ}
    (hp : p ∈ d ∪ e) : p.Prime ∧ 3 ≤ p ∧ IsUnit (N : ZMod p) := by
  have hh : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ K*N ∧ p ≤ U := by
    rcases mem_union.mp hp with h | h
    · exact prime_mem_label hd h
    · exact prime_mem_label he h
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hh.1.coprime_iff_not_dvd]
  exact fun h => hh.2.2.1 (dvd_mul_of_dvd_right h K)

theorem tensorCoeff_norm {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (χ : Family d e) : ‖tensorCoeff d e N χ‖ ≤ singleWeight d e := by
  unfold tensorCoeff singleWeight colH
  rw [norm_prod]
  have hh := prod_le_prod₀
    (f := fun p : (d ∪ e : Finset ℕ) =>
      ‖if p.val ∈ d ∩ e then squareCoeff p.val N (χ p)
          else firstCoeff p.val N (χ p)‖)
    (g := fun p : (d ∪ e : Finset ℕ) => if p.val ∈ d ∩ e then 1 else localH p.val)
    (s := univ) (fun _ _ => norm_nonneg _) (fun p _ => by
      obtain ⟨hpr,h3,hunit⟩ := union_prime_unit hd he p.property
      letI : Fact p.val.Prime := ⟨hpr⟩
      split_ifs
      · exact squareCoeff_norm p.val h3 N hunit (χ p)
      · exact firstCoeff_norm p.val h3 N hunit (χ p))
  refine hh.trans_eq ?_
  rw [prod_coe_sort (d ∪ e) (fun p : ℕ => if p ∈ d ∩ e then 1 else localH p), prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hh : p ∈ d ∩ e <;> simp [hh]

theorem tensor_expansion {K N U n : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) (hn : n ≤ N) :
    ((column N d n * column N e n : ℝ) : ℂ) =
      ∑ χ : Family d e, tensorCoeff d e N χ * tensorEval d e χ n := by
  unfold column
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, ← prod_union_inter]
  unfold tensorCoeff tensorEval
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : (d ∪ e : Finset ℕ)) (χ : DirichletCharacter ℂ p.val) =>
    (if p.val ∈ d ∩ e then squareCoeff p.val N χ else firstCoeff p.val N χ) * χ n)]
  have hprod : (∏ p ∈ d ∪ e, (localColumn N p n : ℂ)) *
      (∏ p ∈ d ∩ e, (localColumn N p n : ℂ)) =
      ∏ p : (d ∪ e : Finset ℕ), if p.val ∈ d ∩ e then
        (localColumn N p.val n : ℂ)^2 else (localColumn N p.val n : ℂ) := by
    rw [prod_coe_sort (d ∪ e) (fun p : ℕ => if p ∈ d ∩ e then
      (localColumn N p n : ℂ)^2 else (localColumn N p n : ℂ))]
    have hf : d ∩ e = (d ∪ e).filter (fun p => p ∈ d ∩ e) := by
      ext p
      simp only [mem_inter, mem_filter, mem_union]
      tauto
    conv_lhs => rw [hf, prod_filter, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    split_ifs <;> ring
  rw [hprod]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpr,h3,hunit⟩ := union_prime_unit hd he p.property
  letI : Fact p.val.Prime := ⟨hpr⟩
  rw [← unitColumn_cast hpr hn]
  by_cases hh : p.val ∈ d ∩ e
  · rw [ite_eq_left hh, unitColumn_square_expansion p.val h3 N n hunit]
    simp [hh]
  · rw [ite_eq_right hh, unitColumn_expansion p.val h3 N n hunit]
    simp [hh]

end
end Second.Frames


