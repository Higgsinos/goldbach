import Second.Frames.InnerTrace
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Uniform elementary summation constants for the Hilbert–Schmidt trace. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

theorem eligible_ge_seven {K N U p : ℕ} (h3 : 3 ∣ K) (h5 : 5 ∣ K)
    (hp : p ∈ eligible K N U) : 7 ≤ p := by
  obtain ⟨_,hpr,hp3,hn⟩ := mem_filter.mp hp
  by_contra! hh
  have he : p = 3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · exact hn (dvd_mul_of_dvd_left h3 N)
  · norm_num at hpr
  · exact hn (dvd_mul_of_dvd_left h5 N)
  · norm_num at hpr

theorem telescoping_seven (U : ℕ) (hU : 6 ≤ U) :
    (∑ p ∈ Icc 7 U, 2/((p:ℝ)*((p:ℝ)-2))) =
      1/5+1/6-1/((U:ℝ)-1)-1/(U:ℝ) := by
  induction U, hU using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hset : Icc 7 (n+1) = insert (n+1) (Icc 7 n) := by
      ext p
      simp only [mem_insert, mem_Icc]
      omega
    rw [hset, sum_insert (by simp), ih]
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have hn0 : (n:ℝ) ≠ 0 := by linarith
    have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
    have hn2 : (n:ℝ)+1 ≠ 0 := by linarith
    have he : 2/(((n:ℝ)+1)*((n:ℝ)+1-2)) = 1/((n:ℝ)-1)-1/((n:ℝ)+1) := by
      rw [show (n:ℝ)+1-2 = (n:ℝ)-1 by ring]
      field_simp [hn1,hn2]
      ring
    rw [he]
    ring

theorem telescoping_sum_upper (U : ℕ) :
    (∑ p ∈ Icc 7 U, 2/((p:ℝ)*((p:ℝ)-2))) ≤ 1/5+1/6 := by
  by_cases hU : 6 ≤ U
  · rw [telescoping_seven U hU]
    have hU' : (6:ℝ) ≤ U := by exact_mod_cast hU
    have h1 : 0 ≤ 1/((U:ℝ)-1) := div_nonneg zero_le_one (by linarith)
    have h2 : 0 ≤ 1/(U:ℝ) := by positivity
    linarith
  · have he : Icc 7 U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := mem_Icc.mp hp
      omega
    rw [he,sum_empty]
    norm_num

theorem euler_product_lt_two (K N U : ℕ) (h3 : 3 ∣ K) (h5 : 5 ∣ K) :
    (∏ p ∈ eligible K N U, (1+2/((p:ℝ)*((p:ℝ)-2)))) < 2 := by
  let P := eligible K N U
  have hsub : P ⊆ Icc 7 U := by
    intro p hp
    exact mem_Icc.mpr ⟨eligible_ge_seven h3 h5 hp, by
      have hh := (mem_filter.mp hp).1
      simpa using hh⟩
  have hs : (∑ p ∈ P, 2/((p:ℝ)*((p:ℝ)-2))) ≤ 1/5+1/6 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
      have hh : (7:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))).trans
      (telescoping_sum_upper U)
  have hprod : (∏ p ∈ P, (1+2/((p:ℝ)*((p:ℝ)-2)))) ≤
      ∏ p ∈ P, exp (2/((p:ℝ)*((p:ℝ)-2))) := by
    apply prod_le_prod₀
    · intro p hp
      have hh : (7:ℝ) ≤ p := by exact_mod_cast (hsub hp |> mem_Icc.mp).1
      exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
    · intro p hp
      linarith [Real.add_one_le_exp (2/((p:ℝ)*((p:ℝ)-2)))]
  rw [← Real.exp_sum] at hprod
  refine hprod.trans_lt ((Real.exp_le_exp.mpr hs).trans_lt ?_)
  have hlog : (1/5+1/6:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hh := Real.exp_lt_exp.mpr hlog
  rwa [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh

theorem innerMass_lt_two {K N U : ℕ} {g : Finset ℕ}
    (h3 : 3 ∣ K) (h5 : 5 ∣ K) (hg : g ∈ labels K N U) (hU : 0 < U) :
    innerMass K N U g < 2 :=
  (innerMass_euler hg hU).trans_lt ((euler_sum_product K N U).trans_lt (euler_product_lt_two K N U h3 h5))

theorem harmonic_upper (U : ℕ) (hU : 1 ≤ U) :
    (∑ p ∈ Icc 1 U, 1/(p:ℝ)) ≤ 1+log U := by
  induction U,hU using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hset : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext p
      simp only [mem_insert,mem_Icc]
      omega
    rw [hset,sum_insert (by simp)]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hl := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
    rw [log_div hn'.ne' (by positivity)] at hl
    have he : (n:ℝ)/(n+1)-1 = -(1/(n+1)) := by field_simp; ring
    rw [he] at hl
    push_cast
    linarith

theorem label_harmonic_upper {K N U : ℕ} (hU : 1 ≤ U) :
    (∑ g ∈ labels K N U, 1/(level g : ℝ)) ≤ 1+log U := by
  let J := labels K N U
  have hinj : Set.InjOn level ↑J := by
    intro d hd e he hh
    have hd' : (level d).primeFactors = d :=
      Nat.primeFactors_prod (fun p hp => (prime_mem_label hd hp).1)
    have he' : (level e).primeFactors = e :=
      Nat.primeFactors_prod (fun p hp => (prime_mem_label he hp).1)
    exact hd'.symm.trans ((congrArg Nat.primeFactors hh).trans he')
  have hsub : J.image level ⊆ Icc 1 U := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨label_level_pos hg,label_level_le hg⟩
  exact (sum_le_sum_of_injOn (f := fun g => 1/(level g:ℝ)) (g := fun (m : ℕ) => 1/(m:ℝ))
    level hinj hsub (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans (harmonic_upper U hU)

theorem HS_trace_numeric {K N U : ℕ} (h3 : 3 ∣ K) (h5 : 5 ∣ K) (hU : 1 ≤ U) :
    (∑ d ∈ labels K N U, ∑ e ∈ labels K N U,
      ((level (d∪e):ℝ)/(U:ℝ)^2)*(singleWeight d e)^2) ≤
      4*(1+log U) := by
  refine (HS_trace (by omega : 0 < U)).trans ?_
  have hh (g : Finset ℕ) (hg : g ∈ labels K N U) :
      (innerMass K N U g)^2 / level g ≤ 4*(1/(level g : ℝ)) := by
    rw [← div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (show (innerMass K N U g)^2 ≤ (2:ℝ)^2 from
      pow_le_pow_left₀ (innerMass_nonneg K N U g) (innerMass_lt_two h3 h5 hg (by omega)).le 2).trans_eq (by norm_num)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (label_harmonic_upper hU) (by norm_num)

end
end Second.Frames

