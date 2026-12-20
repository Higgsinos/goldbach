import Second.Frames.RadicalMass

/-! The lower trace of complete squarefree columns. Regrouping a positive
convolution by the radical of its integer argument gives the trace bound. -/

open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section

def radicalCoefficient (d : Finset ℕ) : ℝ := ∏ p ∈ d, (1+1/((p:ℝ)-2))

theorem radicalCoefficient_nonneg {K N U : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) : 0 ≤ radicalCoefficient d := by
  unfold radicalCoefficient
  apply prod_nonneg
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))

theorem radicalCoefficient_expand {K N U : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) :
    radicalCoefficient d = ∑ r ∈ d.powerset, labelWeight r := by
  unfold radicalCoefficient
  simp only [add_comm (1:ℝ),prod_add,prod_const_one,mul_one]
  exact sum_congr rfl fun r hr => (labelWeight_prod (labels_of_subset hd (mem_powerset.mp hr))).symm

theorem radicalCoefficient_prod {K N U : ℕ} {d : Finset ℕ}
    (hd : d ∈ labels K N U) :
    radicalCoefficient d*(∏ p ∈ d, 1/((p:ℝ)-1)) = labelWeight d := by
  rw [labelWeight_prod hd]
  unfold radicalCoefficient
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (prime_mem_label hd hp).2.1
  field_simp [show (p:ℝ)-2 ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
  ring

theorem radical_labels {K N U n : ℕ} (hKN : 0 < K*N) (heven : 2 ∣ K*N)
    (hn : n ∈ coprimeRange (K*N).primeFactors U) :
    n.primeFactors ∈ labels K N U := by
  obtain ⟨hn',hcop⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnU⟩ := mem_Icc.mp hn'
  unfold labels eligible
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, (Nat.le_of_dvd (by omega : 0 < n) n.prod_primeFactors_dvd).trans hnU⟩
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  have hnKN : ¬ p ∣ K*N := by
    intro h
    exact hcop p (Nat.mem_primeFactors.mpr ⟨hp'.1,h,hKN.ne'⟩) hp'.2.1
  have hp3 : 3 ≤ p := by
    have h2 := hp'.1.two_le
    by_contra! h
    have : p=2 := by omega
    exact hnKN (this ▸ heven)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega : 0 < n) hp'.2.1).trans hnU)),
    hp'.1,hp3,hnKN⟩

theorem positive_radical_sum {K N U : ℕ} (hKN : 0 < K*N) (heven : 2 ∣ K*N) :
    (∑ n ∈ coprimeRange (K*N).primeFactors U,
       (1/(n:ℝ))*radicalCoefficient n.primeFactors) ≤ columnMass (labels K N U) colH := by
  let T := coprimeRange (K*N).primeFactors U
  let J := labels K N U
  have hmap : ∀ n ∈ T, n.primeFactors ∈ J := fun n hn => radical_labels hKN heven hn
  rw [← sum_fiberwise_of_maps_to hmap]
  unfold columnMass
  apply sum_le_sum
  intro d hd
  have hex : (∑ n ∈ T.filter (fun n => n.primeFactors=d),
      1/(n:ℝ)*radicalCoefficient n.primeFactors) =
       (∑ n ∈ T.filter (fun n => n.primeFactors=d),1/(n:ℝ))*radicalCoefficient d := by
    rw [sum_mul]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  rw [hex]
  have hs : T.filter (fun n => n.primeFactors=d) ⊆ radicalRange d U := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1/(n:ℝ)) hs (fun n _ _ => by positivity)).trans
      (radical_geometric (fun p hp => (prime_mem_label hd hp).1))
  exact (mul_le_mul_of_nonneg_right hsum (radicalCoefficient_nonneg hd)).trans_eq
    (by rw [mul_comm,radicalCoefficient_prod hd,labelWeight])

theorem column_convolution {K N U : ℕ} (hKN : 0 < K*N) (heven : 2 ∣ K*N) :
    (∑ r ∈ labels K N U, (labelWeight r/(level r:ℝ))*coprimeH (K*N).primeFactors (U/level r))
      ≤ columnMass (labels K N U) colH := by
  let T := coprimeRange (K*N).primeFactors U
  let J := labels K N U
  have hsingle (r : Finset ℕ) (hr : r ∈ J) :
      labelWeight r/(level r:ℝ)*coprimeH (K*N).primeFactors (U/level r) ≤
        ∑ n ∈ T, if r ⊆ n.primeFactors then labelWeight r/(n:ℝ) else 0 := by
    let S := coprimeRange (K*N).primeFactors (U/level r)
    let F (m : ℕ) := level r*m
    have hrl := label_level_pos hr
    have hrl' : (0:ℝ)<level r := by exact_mod_cast hrl
    have hinj : Set.InjOn F ↑S := fun a ha b hb h => Nat.eq_of_mul_eq_mul_left hrl h
    have hsub : S.image F ⊆ T := by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hm',hcop⟩ := mem_filter.mp hm
      obtain ⟨hm1,hmU⟩ := mem_Icc.mp hm'
      have hF : 0 < F m := Nat.mul_pos hrl (by omega)
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hF,?_⟩,?_⟩
      · unfold F
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hrl).mp hmU
      · intro p hp hpd
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hpd with h|h
        · have hpf : (level r).primeFactors = r :=
            Nat.primeFactors_prod (fun q hq => (prime_mem_label hr hq).1)
          have hp' : p ∈ r := hpf ▸ Nat.mem_primeFactors.mpr ⟨hpr,h,hrl.ne'⟩
          exact (prime_mem_label hr hp').2.2.1 (Nat.dvd_of_mem_primeFactors hp)
        · exact hcop p hp h
    have hval (m : ℕ) (hm : m ∈ S) :
        labelWeight r/(level r:ℝ)*(1/(m:ℝ)) ≤
          if r ⊆ (F m).primeFactors then labelWeight r/(F m:ℝ) else 0 := by
      have hmpos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hmpos' : 0 < (m:ℝ) := by exact_mod_cast hmpos
      have hF : 0 < F m := Nat.mul_pos hrl hmpos
      have hp : r ⊆ (F m).primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨(prime_mem_label hr hp).1,
          dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p) hp) m,hF.ne'⟩
      rw [ite_eq_left hp]
      unfold F
      push_cast
      apply le_of_eq
      field_simp [hrl'.ne',hmpos'.ne']
    have hnon (n : ℕ) (_ : n ∈ T) (_ : n ∉ S.image F) :
        0 ≤ (if r ⊆ n.primeFactors then labelWeight r/(n:ℝ) else 0) := by
      split_ifs
      · exact div_nonneg (labelWeight_nonneg _) (by positivity)
      · rfl
    unfold coprimeH
    rw [mul_sum]
    exact sum_le_sum_of_injOn F hinj hsub hval hnon
  refine (sum_le_sum hsingle).trans ?_
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (positive_radical_sum hKN heven)
  intro n hn
  have h' := radical_labels hKN heven hn
  have hf : J.filter (fun r => r ⊆ n.primeFactors) = n.primeFactors.powerset := by
    ext r
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun hr => ⟨labels_of_subset h' hr,hr⟩⟩
  rw [← sum_filter, hf, radicalCoefficient_expand h', mul_sum]
  apply sum_congr rfl
  intro r hr
  ring

end
end Second.Frames

