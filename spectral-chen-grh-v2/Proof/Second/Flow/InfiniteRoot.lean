import Second.Flow.InfiniteSource

namespace Second.Flow

open scoped BigOperators
open SpectralChen.Resolvent (start points)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitProduct (r : ι → ℝ) : List ι → ℝ
  | [] => 1
  | p::I => primeU r p*unitProduct r I

def unitDebit (r : ι → ℝ) (I : List ι) : ℝ := (I.map (fun p => 1-primeU r p)).sum

lemma unitDebit_nonneg (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (I : List ι) : 0 ≤ unitDebit r I := by
  induction I with
  | nil => simp [unitDebit]
  | cons p I ih => simp only [unitDebit,List.map_cons,List.sum_cons]; exact add_nonneg (sub_nonneg.mpr (primeU_lt_one r p (hr p)).le) ih

lemma unitProduct_pos (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (I : List ι) : 0 < unitProduct r I := by
  induction I with
  | nil => exact zero_lt_one
  | cons p I ih => exact mul_pos (primeU_pos r p (hr p)) ih

lemma unitProduct_lower (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (I : List ι) :
    1-unitDebit r I ≤ unitProduct r I := by
  induction I with
  | nil => simp [unitProduct,unitDebit]
  | cons p I ih =>
    change 1-(1-primeU r p+unitDebit r I) ≤ primeU r p*unitProduct r I
    have h := mul_le_mul_of_nonneg_left ih (primeU_pos r p (hr p)).le
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr (primeU_lt_one r p (hr p)).le) (unitDebit_nonneg r hr I)]

lemma gamma_inv_product (r : ι → ℝ) (I : List ι) : gamma r I = (unitProduct r I)⁻¹ := by
  induction I with
  | nil => simp [gamma,unitProduct]
  | cons p I ih => simp only [gamma,unitProduct,ih,mul_inv_rev]; ring

lemma gamma_upper (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p) (I : List ι) (hdebit : unitDebit r I ≤ 1/1900) :
    gamma r I ≤ 1900/1899 := by
  rw [gamma_inv_product]
  have h := unitProduct_lower r hr I
  have hp := unitProduct_pos r hr I
  rw [inv_eq_one_div]
  apply (one_div_le_one_div_of_le (by norm_num : 0 < (1899/1900:ℝ)) (by linarith)).trans_eq
  norm_num

lemma telescoping_prime_debit (n : ℕ) (hn : 19 ≤ n) :
    (∑ p ∈ Finset.Ioc 19 n, 1/((p:ℝ)*((p:ℝ)-1))) = 1/19-1/n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn,ih]
    push_cast
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hn'.ne',h1]
    <;> ring

lemma prime_debit_sum (r : ι → ℝ) (I : List ι) (n : ι → ℕ)
    (hn : (I.map n).Nodup) (hmin : ∀ p ∈ I, 20 ≤ n p)
    (hrn : ∀ p ∈ I, r p+2=(n p:ℝ)) : unitDebit r I ≤ 1/1900 := by
  classical
  let A := (I.map n).toFinset
  have he : unitDebit r I = ∑ p ∈ A, 1/(100*(p:ℝ)^2) := by
    unfold unitDebit A
    rw [List.sum_toFinset _ hn]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    unfold primeU
    rw [hrn p hp]
    simp only [Function.comp_apply]
    ring
  obtain ⟨M,hM⟩ := A.bddAbove
  have hMA : ∀ a ∈ A, a ≤ max M 19 := fun a ha => (hM ha).trans (le_max_left _ _)
  have hsubset : A ⊆ Finset.Ioc 19 (max M 19) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_Ioc.mpr ⟨by have := hmin p hp; omega, hMA _ ha⟩
  rw [he]
  calc
    _ ≤ ∑ p ∈ A, (1/100:ℝ)*(1/((p:ℝ)*((p:ℝ)-1))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : (19:ℝ)<p := by exact_mod_cast (Finset.mem_Ioc.mp (hsubset hp)).1
      have hp0 : 0 < (p:ℝ) := by linarith
      have hp1 : 0 < (p:ℝ)-1 := by linarith
      rw [show 1/(100*(p:ℝ)^2) = (1/100:ℝ)*(1/(p:ℝ)^2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ ∑ p ∈ Finset.Ioc 19 (max M 19), (1/100:ℝ)*(1/((p:ℝ)*((p:ℝ)-1))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hp _
      have hp' : (19:ℝ)<p := by exact_mod_cast (Finset.mem_Ioc.mp hp).1
      have hp0 : 0 < (p:ℝ) := by linarith
      have hp1 : 0 < (p:ℝ)-1 := by linarith
      positivity
    _ = (1/100:ℝ)*(1/19-1/(max M 19:ℕ)) := by rw [←Finset.mul_sum,telescoping_prime_debit _ (le_max_right _ _)]
    _ ≤ _ := by
      have h : 0 ≤ 1/((max M 19:ℕ):ℝ) := by positivity
      linarith

/-- At every table index the true full-space sign price is bounded by the
numerical half-line point price with the common factor 1.003. -/
theorem infinite_grid_support (r : ι → ℝ) (hr : ∀ p, 1 ≤ r p)
    (L k D v7 B : ℝ) (hB : 0 < B) (hv7 : 0 < v7) (hkey : 324/100*v7 ≤ B)
    (C : Finset ι → ℝ) (I7 : Finset ι)
    (hsource : ∀ x, 0 ≤ x → ∀ b : Bool, InfiniteSupport r L k D x 1 (signValue b) C (prefixAmplitude I7 [])
      ((13/1000:ℝ)*Real.exp (-x)))
    (hcap : ∀ (x : ℝ) (a : ι → ℝ), (∀ p, a p ≤ 1) → InfiniteSupport r L k D x 1 (-1) C a (1002/1000))
    (I : List ι) (hI : I.Nodup) (hdis : ∀ p ∈ I, p ∉ I7) (hclock : ClockOK r v7 B I)
    (hdebit : unitDebit r I ≤ 1/1900) (x : ℝ) (hx : 0 ≤ x) (b : Bool)
    (i : ℕ) (hi : start b ≤ i) (hi' : i ≤ 180)
    (hs : SpectralChen.Resolvent.x i ≤ physicalScale r v7 B I x) :
    InfiniteSupport r L k D x 1 (signValue b) C (prefixAmplitude I7 I) ((1003/1000:ℝ)*((points b i:ℝ)/1000000000)) := by
  have hr' : ∀ p, 0 < r p := fun p => lt_of_lt_of_le zero_lt_one (hr p)
  have hstart : b=true ∨ 1 ≤ physicalScale r v7 B I x := by
    cases b
    · right; have h : SpectralChen.Resolvent.x (start false) ≤ physicalScale r v7 B I x := (SpectralChen.Resolvent.x_mono hi).trans hs
      norm_num [SpectralChen.Resolvent.x,start] at h
      exact h
    · exact Or.inl rfl
  have h := infinite_reading_support r hr L k D v7 B hB hv7 C I7 hsource hcap I hI hdis hclock x hx b hstart
  have hpoint := directReading_at_grid r hr' hB hv7 hkey I hclock x b i hi hi' hs
  have hgamma := gamma_upper r hr I hdebit
  have hgamma1 := gamma_ge_one r hr I
  have hp : 0 ≤ (points b i:ℝ)/1000000000 := by positivity
  have hconst : (1002/1000:ℝ)*gamma r I ≤ 1003/1000 := by linarith only [hgamma]
  intro S hS R lam hlam
  exact (h S hS R lam hlam).trans ((mul_le_mul_of_nonneg_left hpoint (by positivity)).trans (mul_le_mul_of_nonneg_right hconst hp))

end
end Second.Flow
