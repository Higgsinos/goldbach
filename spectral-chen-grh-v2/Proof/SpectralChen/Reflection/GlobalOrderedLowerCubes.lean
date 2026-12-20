import SpectralChen.Reflection.GlobalOrderedLowerEuler
import SpectralChen.Reflection.GlobalOrderedPowers
/-! All exponents from three upwards. The first admissible exponent
starts a geometric progression for each base. -/
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Lower
open Real Finset
variable {u : ℝ} {p m : ℕ}

def cube (u : ℝ) (p k : ℕ) : ℝ :=
  if u < log (↑(p^(k+3):ℕ):ℝ) then 1/√(↑(p^(k+3):ℕ):ℝ) else 0

lemma cube_pos (u : ℝ) (p k : ℕ) : 0 ≤ cube u p k := by
  unfold cube; split <;> positivity

lemma first_le (hu : 15.2 ≤ u) (k : ℕ) (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    1/√(↑(p^(k+3):ℕ):ℝ) ≤ 0.00056 := by
  have hp : 0 < (↑(p^(k+3):ℕ):ℝ) := by
    by_contra! ht
    rw [le_antisymm ht (Nat.cast_nonneg _),log_zero] at h
    linarith
  have he : (1800:ℝ)^2 ≤ (↑(p^(k+3):ℕ):ℝ) := calc
    _ ≤ (2.718:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ ≤ _ := by rw [← exp_nat_mul,← le_log_iff_exp_le hp]; norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith only [(Real.le_sqrt (by norm_num) hp.le).mpr he]

lemma cube_geom (hp : p.Prime) {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 1/√(p:ℝ) ≤ r) (hA : 0 ≤ A)
    (hb : ∀ k : ℕ, u < log (↑(p^(k+3):ℕ):ℝ) → 1/√(↑(p^(k+3):ℕ):ℝ) ≤ A) :
    (∑ k ∈ range m, cube u p k) ≤ A/(1-r) := by
  let s := (range m).filter fun k => u < log (↑(p^(k+3):ℕ):ℝ)
  rw [show (∑ k ∈ range m, cube u p k) =
    ∑ k ∈ s, 1/√(↑(p^(k+3):ℕ):ℝ) by simp only [s,sum_filter,cube]]
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj := hb j (mem_filter.mp (s.min'_mem hs)).2
    have hsub : s ⊆ Ico j m := fun k hk => mem_Ico.mpr
      ⟨s.min'_le _ hk,mem_range.mp (mem_filter.mp hk).1⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [sum_Ico_eq_sum_range]
    have hpow (k : ℕ) : √((p:ℝ)^k) = (√(p:ℝ))^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
    have hi (k : ℕ) : 1/√(↑(p^(j+k+3):ℕ):ℝ) ≤ A*r^k := by
      rw [show j+k+3=j+3+k by omega,pow_add,Nat.cast_mul,Nat.cast_pow p k,
        Real.sqrt_mul (by positivity),hpow,← one_div_mul_one_div,
        ← one_div_pow]
      exact mul_le_mul hj (pow_le_pow_left₀ (by positivity) ht _) (by positivity) hA
    apply le_trans (sum_le_sum (fun k _ => hi k))
    rw [← mul_sum,geom_sum_eq hr'.ne,show (r^(m-j)-1)/(r-1)=(1-r^(m-j))/(1-r)
      by rw [← neg_div_neg_eq]; ring_nf,← mul_div_assoc,div_le_div_iff_of_pos_right (by linarith)]
    linarith only [mul_nonneg hA (pow_nonneg hr (m-j))]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact div_nonneg hA (by linarith)


def fee (p : ℕ) := (if p < 17 then (0.00224:ℝ) else 0) +
  (if p < 145 then (0.00075:ℝ) else 0) +
  (if 145 ≤ p then 1.1 / ((p:ℝ)*√p) else 0)

theorem fee_pos (p : ℕ) : 0 ≤ fee p := by unfold fee; split_ifs <;> positivity

lemma cube_fee (hu : 15.2 ≤ u) (hp : p.Prime) :
    (∑ k ∈ range m, cube u p k) ≤ fee p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : 0 < (p:ℝ) := by linarith
  by_cases ht : p < 17
  · have hr : 1/√(p:ℝ) ≤ 0.75 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1.4) hpp.le).mpr (by linarith)]
    refine (cube_geom hp (by norm_num) (by norm_num) hr (by norm_num) (first_le hu)).trans ?_
    rw [fee,ite_eq_left ht,ite_eq_left (show p<145 by omega),ite_eq_right (show ¬145≤p by omega)]
    norm_num
  by_cases hm : p < 145
  · have ht' : (17:ℝ) ≤ p := by exact_mod_cast (not_lt.mp ht)
    have hr : 1/√(p:ℝ) ≤ 0.25 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [(Real.le_sqrt (by norm_num : (0:ℝ) ≤ 4) hpp.le).mpr (by linarith)]
    refine (cube_geom hp (by norm_num) (by norm_num) hr (by norm_num) (first_le hu)).trans ?_
    rw [fee,ite_eq_right ht,ite_eq_left hm,ite_eq_right (not_le.mpr hm)]
    norm_num
  have ht' : (145:ℝ) ≤ p := by exact_mod_cast (not_lt.mp hm)
  have hr : 1/√(p:ℝ) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num)
    ((Real.le_sqrt (by norm_num) hpp.le).mpr (by linarith))
  have he (k : ℕ) (_ : u < log (↑(p^(k+3):ℕ):ℝ)) :
      1/√(↑(p^(k+3):ℕ):ℝ) ≤ 1/((p:ℝ)*√p) := by
    rw [Nat.cast_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hpp.le,
      ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine (cube_geom hp (by norm_num) (by norm_num) hr (by positivity) he).trans ?_
  rw [fee,ite_eq_right ht,ite_eq_right hm,ite_eq_left (not_lt.mp hm)]
  field_simp; norm_num

theorem fee_sum (M : ℕ) : (∑ p ∈ range M, fee p) ≤ 0.336 := by
  have ha (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
      (∑ p ∈ range M, if p < n then x else 0) ≤ n*x := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card
      (show ((range M).filter (· < n)) ⊆ range n from fun _ h =>
        mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le)) hx
  have hb : (∑ p ∈ range M, if 145 ≤ p then 1.1 / ((p:ℝ)*√p) else 0) ≤ 0.184 := by
    rw [← sum_filter,show ((range M).filter fun p => 145 ≤ p) = Ico 145 M by
      ext p; simp only [mem_filter,mem_range,mem_Ico,and_comm]]
    have hi (p : ℕ) (hp : p ∈ Ico 145 M) :
        1.1 / ((p:ℝ)*√p) ≤ 2.2/√(↑(p-1:ℕ):ℝ) - 2.2/√(↑(p+1-1:ℕ):ℝ) := by
      have hl := (mem_Ico.mp hp).1
      have hl' : (145:ℝ) ≤ p := by exact_mod_cast hl
      have hh := telescope (show 0 < (p:ℝ)-1 by linarith)
      rw [sub_add_cancel] at hh
      rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [hh]
    apply le_trans (sum_le_sum hi)
    rcases le_total 145 M with h|h
    · have hs := sum_Ico_sub (fun p => 2.2/√(↑(p-1:ℕ):ℝ)) h
      rw [sum_sub_distrib] at hs ⊢
      rw [← neg_sub,hs,neg_sub]
      have h0 : 0 ≤ 2.2/√(↑(M-1:ℕ):ℝ) := by positivity
      apply (sub_le_self _ h0).trans
      norm_num
    rw [Ico_eq_empty_of_le h,sum_empty]
    norm_num
  unfold fee
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [ha 17 0.00224 (by norm_num),ha 145 0.00075 (by norm_num),hb]

end SpectralChen.Intervals.Rows.Ordered.Lower
