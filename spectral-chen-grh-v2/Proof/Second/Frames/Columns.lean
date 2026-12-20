import Second.Frames.Inverse
import Mathlib.Data.Nat.Squarefree

/-! The complete squarefree column set, represented by finite sets of
prime factors. Its weights are the actual inverse diagonal weights. -/

open scoped BigOperators
open Finset

namespace Second.Frames
noncomputable section

def eligible (K N U : ℕ) : Finset ℕ :=
  (range (U+1)).filter fun p => Nat.Prime p ∧ 3 ≤ p ∧ ¬ p ∣ K*N

def labels (K N U : ℕ) : Finset (Finset ℕ) :=
  (eligible K N U).powerset.filter fun d => (∏ p ∈ d, p) ≤ U

def localH (p : ℕ) : ℝ := 1 / Real.sqrt ((p:ℝ)-2)

def colH (d : Finset ℕ) : ℝ := ∏ p ∈ d, localH p

def localColumn (N p n : ℕ) : ℝ :=
  ((if p ∣ n then 0 else 1) - ((p:ℝ)-1) *
      (if p ∣ N-n then 1 else 0)) / Real.sqrt ((p:ℝ)-2)

def column (N : ℕ) (d : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ d, localColumn N p n

theorem prime_mem_label {K N U p : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) (hp : p ∈ d) :
    p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ K*N ∧ p ≤ U := by
  unfold labels at hd
  have hh := (mem_powerset.mp (mem_filter.mp hd).1) hp
  have hh' := (mem_filter.mp hh)
  exact ⟨hh'.2.1, hh'.2.2.1, hh'.2.2.2, by simpa using hh'.1⟩

theorem colH_pos {K N U : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) : 0 < colH d := by
  apply prod_pos
  intro p hp
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  exact div_pos zero_lt_one (Real.sqrt_pos.2 (by linarith))

theorem localH_sq {p : ℕ} (hp : 3 ≤ p) :
    (localH p)^2 = 1/((p:ℝ)-2) := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold localH
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]

theorem erase_mem_labels {K N U p : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) (hp : p ∈ d) :
    d.erase p ∈ labels K N U := by
  unfold labels at *
  obtain ⟨hsub, hprod⟩ := mem_filter.mp hd
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ((erase_subset p d).trans (mem_powerset.mp hsub)), ?_⟩
  have hpr : p.Prime := (mem_filter.mp ((mem_powerset.mp hsub) hp)).2.1
  rw [← prod_erase_mul _ _ hp] at hprod
  exact (Nat.le_mul_of_pos_right _ hpr.pos).trans hprod

theorem erased_weight {K N U p : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) (hp : p ∈ d) :
    (colH (d.erase p))^2 = ((p:ℝ)-2)*(colH d)^2 := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  have he : colH d = colH (d.erase p) * localH p := by
    exact (prod_erase_mul _ _ hp).symm
  rw [he, mul_pow, localH_sq (prime_mem_label hd hp).2.1]
  field_simp [show (p:ℝ)-2 ≠ 0 by linarith]

theorem columnMass_pos (K N : ℕ) {U : ℕ} (hU : 1 ≤ U) :
    0 < columnMass (labels K N U) colH := by
  have he : ∅ ∈ labels K N U := by simp [labels, hU]
  have hh : (colH ∅)^2 ≤ columnMass (labels K N U) colH := by
    exact single_le_sum (f := fun d => (colH d)^2) (fun d _ => sq_nonneg _) he
  simpa [colH] using lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by simpa [colH] using hh)

/-- Deleting p injects the columns containing it into the complementary set.
The change in weight gives the missing-column upper bound. -/
theorem column_loss_one (K N U p : ℕ) (hp : 3 ≤ p) :
    (∑ d ∈ (labels K N U).filter (fun d => p ∈ d), (colH d)^2) ≤
      columnMass (labels K N U) colH / ((p:ℝ)-1) := by
  let J := labels K N U
  let E := J.filter (fun d => p ∈ d)
  let F := J.filter (fun d => p ∉ d)
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hinj : Set.InjOn (fun d : Finset ℕ => d.erase p) ↑E := by
    intro d hd e he eq
    have hd' : p ∈ d := (mem_filter.mp hd).2
    have he' : p ∈ e := (mem_filter.mp he).2
    change d.erase p = e.erase p at eq
    rw [← insert_erase hd', ← insert_erase he', eq]
  have hsub : E.image (fun d => d.erase p) ⊆ F := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨he', hep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨erase_mem_labels he' hep, notMem_erase _ _⟩
  have hh := sum_le_sum_of_injOn (f := fun d => ((p:ℝ)-2)*(colH d)^2)
    (g := fun d => (colH d)^2) (fun d => d.erase p) hinj hsub
    (fun d hd => (erased_weight (mem_filter.mp hd).1 (mem_filter.mp hd).2).ge)
    (fun _ _ _ => sq_nonneg _)
  rw [← mul_sum] at hh
  have hsplit : (∑ d ∈ E, (colH d)^2) + (∑ d ∈ F, (colH d)^2) =
      columnMass J colH := sum_filter_add_sum_filter_not J _ _
  change (∑ d ∈ E, (colH d)^2) ≤ columnMass J colH / ((p:ℝ)-1)
  apply (le_div_iff₀ (by linarith : (0:ℝ)<(p:ℝ)-1)).2
  nlinarith only [hh, hsplit]

theorem column_on_true_reflection {K N U n : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) (ht : (N-n).Prime) (htU : U < N-n) :
    column N d n = if ∀ p ∈ d, ¬ p ∣ n then colH d else 0 := by
  classical
  have hp (p : ℕ) (hp : p ∈ d) : ¬ p ∣ N-n := by
    obtain ⟨hpr, _, _, hU⟩ := prime_mem_label hd hp
    intro hdiv
    have h := (Nat.dvd_prime ht).mp hdiv
    rcases h with he | he
    · exact hpr.ne_one he
    · omega
  by_cases hn : ∀ p ∈ d, ¬ p ∣ n
  · rw [ite_eq_left hn]
    unfold column colH
    apply prod_congr rfl
    intro p hpd
    simp [localColumn, localH, hn p hpd, hp p hpd]
  · rw [ite_eq_right hn]
    push Not at hn
    obtain ⟨p, hpd, hpn⟩ := hn
    unfold column
    apply prod_eq_zero hpd
    simp [localColumn, hpn, hp p hpd]

end
end Second.Frames

